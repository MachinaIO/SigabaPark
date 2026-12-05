import Definitions.Def_Foundations_MerkleOnlineVisits

open Foundations Foundations.MerkleOnlineVisits SigabaNeo Foundations.MerkleSlotSimulation

theorem solution (B g : ℕ) (pk : (List Bool)) (pool : ℕ → (List Bool) × (List Bool)) (seen todo : Visits (List Bool)) (guess : g≤B)
    (fit : Fits B g pk pool seen todo) :
    assign B g pk pool seen.length (tape pool pk g seen) todo=PMF.pure (tape pool pk g (seen++todo)) := by
  exact Foundations.MerkleOnlineVisits.assigned B g pk pool seen todo guess fit
