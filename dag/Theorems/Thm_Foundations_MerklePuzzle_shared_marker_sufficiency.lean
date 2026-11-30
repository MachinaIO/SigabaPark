import Definitions.Def_Foundations_MerklePuzzleMarkerColumn

open Foundations MerklePuzzle MerklePuzzleMarkerColumn

theorem Foundations.MerklePuzzle.shared_marker_sufficiency
    {I K M : Type} [Fintype K] [DecidableEq M] (E G : K → Equiv.Perm M)
    (zero : M) (markers : I → M) (same : ∀ k,E k zero=G k zero) :
    (fun i => candidates E zero (markers i)) = (fun i => candidates G zero (markers i)) := by
  sorry
