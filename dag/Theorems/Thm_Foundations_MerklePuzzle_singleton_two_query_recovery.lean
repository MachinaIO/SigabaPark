import Definitions.Def_Foundations_MerklePuzzleSingleton

open Foundations MerklePuzzleSingleton

theorem Foundations.MerklePuzzle.singleton_two_query_recovery
    {I M : Type} [Fintype I] [DecidableEq M]
    [Fintype M] [Nonempty M] [Nonempty I] [DecidableEq I]
    (zero : M) (label : I → M) (hi : Function.Injective label) :
    (MerklePuzzleFullRecovery.experiment (PMF.pure ()) zero label (fun _ => questions) 2 (fun _ => result zero)).toOuterMeasure {true}=1 := by
  sorry
