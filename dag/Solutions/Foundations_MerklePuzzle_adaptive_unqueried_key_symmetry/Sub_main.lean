import Definitions.Def_Foundations_MerklePuzzleAdaptive

open Foundations MerklePuzzleTranscript MerklePuzzleAdaptive PermutationDomains

theorem solution
    {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K]
    (zero : M) (label secret : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (v : View K I M) (a b : K)
    (ha : ∀ z ∈ v.2, z.1 ≠ a) (hb : ∀ z ∈ v.2, z.1 ≠ b) :
    let D := Cslib.Probability.PMF.uniformOfFintype (World K M I)
    let obs := view zero label secret perm j ask Q
    D.toOuterMeasure {w | obs w = v ∧ w.2 (perm j) = a} =
      D.toOuterMeasure {w | obs w = v ∧ w.2 (perm j) = b} := by
  classical
  intro D obs
  let e := Equiv.swap a b
  let f : Equiv.Perm (World K M I) := rename e
  have stay (w : World K M I) (hw : obs w = v) : obs (f w) = v := by
    rw [show obs (f w) = obs w from view_fixed e _ _ _ _ _ _ _ w (by
      intro z hz
      change z ∈ (obs w).2 at hz
      rw [hw] at hz
      exact Equiv.swap_apply_of_ne_of_ne (ha z hz) (hb z hz)),hw]
  have rev (w : World K M I) : f (f w) = w := by
    simp [f,rename,e]
  have inv (w : World K M I) : obs (f w) = v ↔ obs w = v :=
    ⟨fun h => rev w ▸ stay (f w) h,stay w⟩
  have law : D.map f = D := Cslib.Probability.PMF.uniformOfFintype_map_equiv f
  calc
    _ = (D.map f).toOuterMeasure {w | obs w=v ∧ w.2 (perm j)=b} := by
      rw [PMF.toOuterMeasure_map_apply]
      apply congrArg D.toOuterMeasure
      ext w
      change (obs w=v ∧ w.2 (perm j)=a) ↔ (obs (f w)=v ∧ e (w.2 (perm j))=b)
      rw [inv]
      have h : e b = a := Equiv.swap_apply_right a b
      rw [← e.apply_symm_apply b,Equiv.apply_eq_iff_eq]
      simp [e]
    _ = _ := by rw [law]
