import Definitions.Def_Foundations_MerklePuzzleFullRecovery

open Foundations MerklePuzzleAdaptive MerklePuzzleRecovery MerklePuzzleFullRecovery PermutationDomains

theorem solution
    {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]
    {R : Type} [Nonempty I] (coins : PMF R) (zero : M) (label : I → M)
    (ask : R → Public I M → Ask K M) (Q : ℕ) (guess : R → View K I M → M)
    (hq : Q≤Fintype.card K) (hm : (known zero label)ᶜ.Nonempty) :
    (experiment coins zero label ask Q guess).toOuterMeasure {true} ≤
      (Q : ENNReal)/(Fintype.card K+1-Q : ℕ) + (known zero label).card/(Fintype.card M : ENNReal) +
      1/((known zero label)ᶜ.card : ENNReal) := by
  exact full coins zero label ask Q guess hq hm
