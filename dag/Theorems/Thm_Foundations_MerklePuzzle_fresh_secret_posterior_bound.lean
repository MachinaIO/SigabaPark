import Definitions.Def_Foundations_MerklePuzzleSecretView

open Foundations MerklePuzzleTranscript MerklePuzzleAdaptive MerklePuzzleSecretView PermutationDomains

theorem Foundations.MerklePuzzle.fresh_secret_posterior_bound
    {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]
    (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (v : View K I M) (guess : M)
    (hg : guess ∉ exposed zero label v) :
    let D := Cslib.Probability.PMF.uniformOfFintype (Sample K M I)
    let look := obs zero label perm j ask Q
    ((Fintype.card M - (1+Fintype.card I+v.2.length) : ℕ) : ENNReal) *
      D.toOuterMeasure {w | look w=v ∧ w.2 (perm j)=guess} ≤ D.toOuterMeasure {w | look w=v} := by
  sorry
