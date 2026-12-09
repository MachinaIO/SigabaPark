import Definitions.Def_Foundations_MerklePuzzleMarkerColumn

open Foundations MerklePuzzle MerklePuzzleMarkerColumn

theorem solution
    {I K M : Type} [Fintype K] [DecidableEq M] (E G : K → Equiv.Perm M)
    (zero : M) (markers : I → M) (same : ∀ k,E k zero=G k zero) :
    (fun i => candidates E zero (markers i)) = (fun i => candidates G zero (markers i)) := by
  exact sufficient E G zero markers same
