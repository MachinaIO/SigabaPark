import Definitions.Def_Foundations_HORSTHonestCoupling

open Foundations
open Foundations.HORSTHonestCoupling SigabaNeo Cslib MerkleTree GeneralLamport.Native HORSTPlantedLayout

theorem solution (a : Config) (q : Params) (j : Position.Idx a) (f mask : (List Bool) → (List Bool)) (Ask Forge : Machine)
    (event : (List Bool) → (List Bool) → Bool) :
    (Probability.PMF.uniformOfFintype (Hybrid.Bits a)).bind (fun x =>
      (Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind fun t =>
        trial a q j f mask Ask Forge (secrets a t) (images a j (a.f (PRF.funWord x)) t) (a.f (PRF.funWord x)) event)=
    (Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind (honest a q j f mask Ask Forge event) := by
  exact Foundations.HORSTHonestCoupling.coupling a q j f mask Ask Forge event
