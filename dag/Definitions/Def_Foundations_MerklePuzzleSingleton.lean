import Definitions.Def_Foundations_MerklePuzzleFullRecovery

/-! # A finite counterexample to the slot-times-key query estimate

Protocol 10.1 permits a singleton ideal-key space. In that case all public
second components encode distinct labels under the same uniform permutation.
The proof concerns an ideal permutation on an arbitrary finite block space,
without assumptions about its implementation.
-/
namespace Foundations.MerklePuzzleSingleton
open MerklePuzzle MerklePuzzleTranscript MerklePuzzleAdaptive MerklePuzzleSecretView
open MerklePuzzleFullRecovery PermutationDomains Cslib.Probability
variable {I M : Type} [Fintype I] [DecidableEq M]

noncomputable def payload (pub : Public I M) (cipherLabel : M) : Option M :=
  ((Finset.univ.toList.find? (fun i => (pub.1 i).2.1=cipherLabel)).map (fun i => (pub.1 i).1))

noncomputable def questions (pub : Public I M) : Ask Unit M
  | [] => pub.2.map (fun reply => ((),false,reply))
  | [(_,_,label)] => (payload pub label).map (fun c => ((),true,c))
  | _ => none

def result (zero : M) (v : View Unit I M) : M :=
  match v.2 with
  | (_,plain,_) :: _ => plain
  | [] => zero

theorem public_reply (E : Tables Unit M) (zero l s : M) :
    bob E zero (puzzle E zero l s ())=some (l,s) := by
  have eq : candidates E zero (E () zero)={()} := by ext k;cases k;simp [candidates]
  unfold bob
  simp [puzzle,eq]

theorem lookup (pub : Public I M) (j : I) (inj : Function.Injective (fun i => (pub.1 i).2.1)) :
    payload pub (pub.1 j).2.1=some (pub.1 j).1 := by
  classical
  let xs := (Finset.univ : Finset I).toList
  have hit : ∃ i ∈ xs, decide ((pub.1 i).2.1=(pub.1 j).2.1)=true := ⟨j,by simp [xs],by simp⟩
  cases h : xs.find? (fun i => decide ((pub.1 i).2.1=(pub.1 j).2.1)) with
  | none =>
    obtain ⟨i,hi,hy⟩ := hit
    exact False.elim ((List.find?_eq_none.mp h i hi) hy)
  | some i =>
    have he := List.find?_some h
    have eq : i=j := inj (of_decide_eq_true he)
    unfold payload
    change (xs.find? _).map _=_
    rw [h,eq];rfl

theorem pointwise (zero : M) (label : I → M) (hi : Function.Injective label)
    (perm : Equiv.Perm I) (j : I) (s : Sample Unit M I) :
    result zero (obs zero label perm j questions 2 s) = s.2 (perm j) := by
  let pub := transcript zero label s.2 perm j s.1
  let E := s.1.1 ()
  have reply : pub.2=some (label (perm j)) := by
    change (bob s.1.1 zero (puzzle s.1.1 zero _ _ (s.1.2 (perm j)))).map Prod.fst=_
    rw [show s.1.2 (perm j)=() from Subsingleton.elim ..,public_reply];rfl
  have second (i : I) : (pub.1 i).2.1=E (label (perm i)) := rfl
  have inj : Function.Injective (fun i => (pub.1 i).2.1) := by
    intro a b h; change (pub.1 a).2.1=(pub.1 b).2.1 at h; rw [second,second] at h;exact perm.injective (hi (E.injective h))
  have read := lookup pub j inj
  rw [second] at read
  change result zero (pub,log (questions pub) s.1.1 2) = _
  simp [result,log,questions,reply,step,show s.1.1 () (label (perm j))=E (label (perm j)) from rfl,read]
  change E.symm (E (s.2 (perm j)))=_
  exact E.symm_apply_apply _

theorem probability_one [Fintype M] [Nonempty M] [Nonempty I] [DecidableEq I]
    (zero : M) (label : I → M) (hi : Function.Injective label) :
    (MerklePuzzleFullRecovery.experiment (PMF.pure ()) zero label (fun _ => questions) 2 (fun _ => result zero)).toOuterMeasure {true}=1 := by
  unfold MerklePuzzleFullRecovery.experiment
  rw [PMF.pure_bind]
  have eq (h : Equiv.Perm I × I) : (PMF.uniformOfFintype (Sample Unit M I)).map (fun s =>
      decide (s.2 (h.1 h.2)=result zero (obs zero label h.1 h.2 questions 2 s)))=PMF.pure true := by
    simp only [pointwise zero label hi,decide_true];exact PMF.map_const _ _
  simp only [eq,PMF.bind_const]
  simp

end Foundations.MerklePuzzleSingleton
