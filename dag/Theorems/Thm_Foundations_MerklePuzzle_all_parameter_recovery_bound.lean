import Definitions.Def_Foundations_MerklePuzzleFullRecovery

open Foundations MerklePuzzleAdaptive MerklePuzzleRecovery MerklePuzzleFullRecovery PermutationDomains

theorem Foundations.MerklePuzzle.all_parameter_recovery_bound
    {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]
    {R : Type} [Nonempty I] (coins : PMF R) (zero : M) (label : I → M)
    (ask : R → Public I M → Ask K M) (Q : ℕ) (guess : R → View K I M → M) :
    (experiment coins zero label ask Q guess).toOuterMeasure {true} ≤
      risk (Fintype.card K) (Fintype.card M) (known zero label).card Q := by
  sorry
