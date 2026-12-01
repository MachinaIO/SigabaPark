import Definitions.Def_Foundations_HORSTFreshGain

open Foundations
open Foundations.HORSTFreshGain SigabaNeo Cslib MerkleTree GeneralLamport.Native HORSTHonestCoupling HORSTPlantedDriver HORSTPlantedLayout

theorem Foundations.HORSTFreshGain.fresh_event_bound (a : Config) (q : Params) (j : Position.Idx a) (f mask : (List Bool) → (List Bool)) (Ask Forge : Machine)
    (event : (List Bool) → (List Bool) → Bool) (y : (List Bool)) :
    ((Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind fun t =>
      trial a q j f mask Ask Forge (secrets a t) (images a j y t) y event) true ≤
      ((views a j q f mask Ask Forge y).map (event y)) true := by
  sorry
