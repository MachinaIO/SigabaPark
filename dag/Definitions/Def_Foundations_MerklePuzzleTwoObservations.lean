import Definitions.Def_Foundations_MerklePuzzleSingleton
import Definitions.Def_Foundations_MerklePuzzleColumnCollision
import Definitions.Def_Foundations_MerklePuzzleMarkerColumn

/-! # Two-query counterexample in the shared ideal cipher

Evaluations from different keys and fixed public columns are distinct except
on a small ideal-permutation collision event. Conditional on the selected
key having one fixed label, two observations of that key then determine the
selected block, even though the chosen puzzle slot was private.
-/
namespace Foundations.MerklePuzzleTwoObservations
open MerklePuzzle MerklePuzzleTranscript MerklePuzzleAdaptive MerklePuzzleSecretView PermutationDomains
open MerklePuzzleColumnCollision Cslib.Probability

variable {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
  [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]

noncomputable def observe (key : K) (pub : Public I M) : Ask K M
  | [] => pub.2.map (fun reply => (key,false,reply))
  | [(_,_,l)] => (MerklePuzzleSingleton.payload pub l).map (fun c => (key,true,c))
  | _ => none

def readout (zero : M) (v : View K I M) : M :=
  match v.2 with
  | (_,p,_) :: _ => p
  | [] => zero

theorem determined (zero : M) (label : I → M) (injective : Function.Injective label)
    (perm : Equiv.Perm I) (j : I) (s : Sample K M I) (h : Good zero label s) (key : K)
    (hk : s.1.2 (perm j)=key) :
    readout zero (obs zero label perm j (observe key) 2 s)=s.2 (perm j) := by
  let pub := transcript zero label s.2 perm j s.1
  let E := s.1.1
  let keys := s.1.2
  have unique : candidates E zero (E key zero)={key} := by
    ext a
    rw [MerklePuzzleMarkerColumn.fibre]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro eq;by_contra ne;exact h a key none none ne eq
    · rintro rfl;rfl
  have reply : pub.2=some (label (perm j)) := by
    change (bob E zero (puzzle E zero (label (perm j)) (s.2 (perm j)) (s.1.2 (perm j)))).map Prod.fst=_
    rw [hk];simp [bob,puzzle,unique]
  have sec (i : I) : (pub.1 i).2.1=E (keys (perm i)) (label (perm i)) := rfl
  have inj : Function.Injective (fun i => (pub.1 i).2.1) := by
    intro a b eq
    change (pub.1 a).2.1=(pub.1 b).2.1 at eq
    rw [sec,sec] at eq
    by_cases k : keys (perm a)=keys (perm b)
    · rw [k] at eq; exact perm.injective (injective ((E _).injective eq))
    · exact False.elim (h _ _ (some (perm a)) (some (perm b)) k eq)
  have read := MerklePuzzleSingleton.lookup pub j inj
  rw [sec,show keys (perm j)=key from hk] at read
  change readout zero (pub,log (observe key pub) E 2)=_
  simp [log,observe,reply,step,read,readout]
  change (E key).symm (E (keys (perm j)) (s.2 (perm j))) = _
  rw [show keys (perm j)=key from hk,Equiv.symm_apply_apply]

theorem key_marginal (i : I) :
    (PMF.uniformOfFintype (Sample K M I)).map (fun s => s.1.2 i)=PMF.uniformOfFintype K := by
  rw [←PMF.uniformOfFintype_prod,_root_.PMF.map_bind]
  have drop (w : World K M I) : ((PMF.uniformOfFintype (I → M)).map (fun t => (w,t))).map
      (fun s => s.1.2 i)=PMF.pure (w.2 i) := by
    rw [_root_.PMF.map_comp]; exact _root_.PMF.map_const (PMF.uniformOfFintype (I → M)) (w.2 i)
  simp only [drop]
  change (PMF.uniformOfFintype (World K M I)).map (fun w => w.2 i)=_
  rw [←PMF.uniformOfFintype_prod,_root_.PMF.map_bind]
  have eq (E : Tables K M) : ((PMF.uniformOfFintype (I → K)).map (fun ks => (E,ks))).map
      (fun s => s.2 i)=PMF.uniformOfFintype K := by
    rw [_root_.PMF.map_comp,←PMF.pi_uniformOfFintype];exact PMF.pi_map_eval _ i
  simp only [eq,_root_.PMF.bind_const]

noncomputable def error (keys slots blocks : ℕ) : ENNReal := (keys : ENNReal)^2 * (slots+1 : ENNReal)^2 / blocks

theorem lower (zero : M) (label : I → M) (hi : Function.Injective label) (perm : Equiv.Perm I)
    (j : I) (key : K) :
    let D := PMF.uniformOfFintype (Sample K M I)
    1/(Fintype.card K : ENNReal) ≤ D.toOuterMeasure {s | s.2 (perm j)=
      readout zero (obs zero label perm j (observe key) 2 s)} +
      error (Fintype.card K) (Fintype.card I) (Fintype.card M) := by
  classical
  intro D
  let yes : Set (Sample K M I) := {s | s.2 (perm j)=readout zero (obs zero label perm j (observe key) 2 s)}
  let bad : Set (Sample K M I) := {s | ¬Good zero label s}
  have sub : {s : Sample K M I | s.1.2 (perm j)=key} ⊆ yes ∪ bad := by
    intro s hs; by_cases g : Good zero label s
    · exact Or.inl (determined zero label hi perm j s g key hs).symm
    · exact Or.inr g
  have mass : D.toOuterMeasure {s | s.1.2 (perm j)=key} = 1/(Fintype.card K : ENNReal) := by
    change D.toOuterMeasure ((fun s : Sample K M I => s.1.2 (perm j)) ⁻¹' {key})=_
    rw [←_root_.PMF.toOuterMeasure_map_apply,key_marginal,_root_.PMF.toOuterMeasure_apply_singleton,PMF.uniformOfFintype_apply,one_div]
  exact mass ▸ (D.toOuterMeasure.mono sub).trans ((MeasureTheory.measure_union_le (μ:=D.toOuterMeasure) yes bad).trans
    (add_le_add le_rfl (collisions zero label)))

theorem full_lower [Nonempty I] (zero : M) (label : I → M) (hi : Function.Injective label) (key : K) :
    let P := MerklePuzzleFullRecovery.experiment (PMF.pure ()) zero label (fun _ => observe key) 2 (fun _ => readout zero)
    1/(Fintype.card K : ENNReal) ≤ P.toOuterMeasure {true} +
      error (Fintype.card K) (Fintype.card I) (Fintype.card M) := by
  classical
  intro P
  let D := PMF.uniformOfFintype (Sample K M I)
  let H := PMF.uniformOfFintype (Equiv.Perm I × I)
  let U (h : Equiv.Perm I × I) := D.map fun s => decide
    (s.2 (h.1 h.2)=readout zero (obs zero label h.1 h.2 (observe key) 2 s))
  let B := error (Fintype.card K) (Fintype.card I) (Fintype.card M)
  have point (h : Equiv.Perm I × I) : 1/(Fintype.card K : ENNReal) ≤ (U h).toOuterMeasure {true}+B := by
    dsimp only [U]; rw [_root_.PMF.toOuterMeasure_map_apply]
    convert lower zero label hi h.1 h.2 key using 1
    congr 2; ext; simp
  have exp : P=H.bind U := by unfold P MerklePuzzleFullRecovery.experiment;rw [_root_.PMF.pure_bind]
  rw [exp,_root_.PMF.toOuterMeasure_bind_apply]
  calc
    _ = ∑' h, H h * (1/(Fintype.card K : ENNReal)) := by rw [ENNReal.tsum_mul_right,_root_.PMF.tsum_coe,one_mul]
    _ ≤ ∑' h, H h*((U h).toOuterMeasure {true}+B) := tsum_le_tsum fun h => mul_le_mul' le_rfl (point h)
    _ = _ := by simp only [mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,_root_.PMF.tsum_coe,one_mul,B]

end Foundations.MerklePuzzleTwoObservations
