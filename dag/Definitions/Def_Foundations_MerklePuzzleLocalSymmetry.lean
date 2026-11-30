import Definitions.Def_Foundations_MerklePuzzleGuessBound

/-! # Plaintext symmetry at the selected puzzle key

For Protocol 10.1, a permutation acting only at the selected key preserves
every puzzle if it fixes the labels and marker. All secrets encrypted at
that same key move together, including when Alice repeats a key.
-/
namespace Foundations.MerklePuzzleLocalSymmetry
open MerklePuzzle MerklePuzzleTranscript MerklePuzzleAdaptive MerklePuzzleSecretView PermutationDomains

def atKey {K M : Type} [DecidableEq K] (e : Equiv.Perm M) (k a : K) : Equiv.Perm M :=
  if a=k then e else Equiv.refl M

def change {K M I : Type} [DecidableEq K] (e : Equiv.Perm M) (i : I) :
    Equiv.Perm (Sample K M I) where
  toFun s := ((fun a => (atKey e (s.1.2 i) a).symm.trans (s.1.1 a),s.1.2),
    fun l => atKey e (s.1.2 i) (s.1.2 l) (s.2 l))
  invFun s := ((fun a => (atKey e (s.1.2 i) a).trans (s.1.1 a),s.1.2),
    fun l => (atKey e (s.1.2 i) (s.1.2 l)).symm (s.2 l))
  left_inv s := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · funext a; ext x; simp
    · funext l; simp
  right_inv s := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · funext a; ext x; simp
    · funext l; simp

theorem pub {K M I : Type} [Fintype K] [DecidableEq K] [DecidableEq M] (e : Equiv.Perm M)
    (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I) (s : Sample K M I)
    (hz : e zero=zero) (hl : ∀ i, e (label i)=label i) :
    let t := change e (perm j) s
    transcript zero label t.2 perm j t.1 = transcript zero label s.2 perm j s.1 := by
  intro t
  let F := atKey e (s.1.2 (perm j))
  have fix (a : K) (x : M) (hx : e x=x) : F a x=x := by
    by_cases h : a=s.1.2 (perm j) <;> simp [F,atKey,h,hx]
  have inv (a : K) (x : M) (hx : e x=x) : (F a).symm x=x := ((F a).symm_apply_eq).2 (fix a x hx).symm
  have ps : puzzles zero label t.2 perm t.1 = puzzles zero label s.2 perm s.1 := by
    funext l
    let a := s.1.2 (perm l)
    change ((s.1.1 a) ((F a).symm (F a (s.2 (perm l)))), (s.1.1 a) ((F a).symm (label (perm l))),
      (s.1.1 a) ((F a).symm zero)) = _
    rw [Equiv.symm_apply_apply,inv _ _ (hl _),inv _ _ hz]; rfl
  unfold transcript
  rw [ps]
  refine Prod.ext rfl ?_
  let p := puzzles zero label s.2 perm s.1 j
  have cand : candidates t.1.1 zero p.2.2 = candidates s.1.1 zero p.2.2 := by
    ext a
    simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and]
    change F a ((s.1.1 a).symm p.2.2)=zero ↔ _
    rw [← fix a zero hz,Equiv.apply_eq_iff_eq,fix a zero hz]
  change (bob t.1.1 zero p).map Prod.fst = (bob s.1.1 zero p).map Prod.fst
  unfold bob
  rw [cand]
  split
  next a ha =>
    have mem : s.1.2 (perm j) ∈ candidates s.1.1 zero p.2.2 := by simp [p,puzzles,publicPuzzle,puzzle,candidates]
    change _ ∈ (candidates s.1.1 zero p.2.2).val at mem
    rw [Multiset.toList_eq_singleton_iff.mp ha] at mem
    have eq : s.1.2 (perm j)=a := by simpa using mem
    subst a
    change some (F _ ((s.1.1 _).symm ((s.1.1 _) (label (perm j))))) = _
    simp [p,puzzles,publicPuzzle,puzzle,fix _ _ (hl _)]
  next => rfl

theorem log_congr {K M : Type} (E G : Tables K M) (ask : Ask K M) (q : ℕ)
    (h : ∀ z ∈ log ask E q, G z.1=E z.1) : log ask G q=log ask E q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have sub : ∀ z ∈ log ask E q, z ∈ log ask E (q+1) := by
      intro z hz; simp only [log]; split
      · exact hz
      · exact List.mem_cons_of_mem _ hz
    rw [log,ih (fun z hz => h z (sub z hz)),log]
    split
    · rfl
    · rename_i a ha
      have mem : step E a ∈ log ask E (q+1) := by simp [log,ha]
      have eq := h _ mem
      rcases a with ⟨k,d,x⟩; cases d <;> simp_all [step]

def Miss {K M I : Type} (v : View K I M) (k : K) : Prop := ∀ z ∈ v.2, z.1 ≠ k

theorem same {K M I : Type} [Fintype K] [DecidableEq K] [DecidableEq M] (e : Equiv.Perm M)
    (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I) (ask : Public I M → Ask K M)
    (q : ℕ) (s : Sample K M I) (hz : e zero=zero) (hl : ∀ i, e (label i)=label i)
    (miss : Miss (obs zero label perm j ask q s) (s.1.2 (perm j))) :
    obs zero label perm j ask q (change e (perm j) s) = obs zero label perm j ask q s := by
  unfold obs view
  rw [pub e zero label perm j s hz hl]
  dsimp only
  refine Prod.ext rfl ?_
  apply log_congr
  intro z hz
  have h := miss z hz
  simp [change,atKey,h]

end Foundations.MerklePuzzleLocalSymmetry
