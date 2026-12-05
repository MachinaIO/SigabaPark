import Definitions.Def_Foundations_MerklePuzzleTwoObservations

open Foundations MerklePuzzleTwoObservations

theorem solution
    {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]
    [Nonempty I] (zero : M) (label : I → M) (hi : Function.Injective label) (key : K) :
    let P := MerklePuzzleFullRecovery.experiment (PMF.pure ()) zero label (fun _ => observe key) 2 (fun _ => readout zero)
    1/(Fintype.card K : ENNReal) ≤ P.toOuterMeasure {true} +
      error (Fintype.card K) (Fintype.card I) (Fintype.card M) := by
  exact MerklePuzzleTwoObservations.full_lower zero label hi key
