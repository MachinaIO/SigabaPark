import Definitions.Def_Foundations_MerklePuzzleAdaptive

open Foundations MerklePuzzleTranscript MerklePuzzleAdaptive PermutationDomains

theorem Foundations.MerklePuzzle.adaptive_unqueried_key_symmetry
    {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K]
    (zero : M) (label secret : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (v : View K I M) (a b : K)
    (ha : ∀ z ∈ v.2, z.1 ≠ a) (hb : ∀ z ∈ v.2, z.1 ≠ b) :
    let D := Cslib.Probability.PMF.uniformOfFintype (World K M I)
    let obs := view zero label secret perm j ask Q
    D.toOuterMeasure {w | obs w = v ∧ w.2 (perm j) = a} =
      D.toOuterMeasure {w | obs w = v ∧ w.2 (perm j) = b} := by
  sorry
