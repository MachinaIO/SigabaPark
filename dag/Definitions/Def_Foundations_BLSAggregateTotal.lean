import Definitions.Def_Foundations_BLSAggregateCostComposition
namespace Foundations.BLSAggregateTotal
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateHost MerkleBounds
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
attribute [local irreducible] resources arg BLSAggregateEnvelopeCost.size
  BLSClosedAggregate.machine BLSClosedDriver.machine
theorem uniform : ∃ k e : ℕ, ∀ {J : Type} [Fintype J] [DecidableEq J]
    (G : Certified.Params) (c : J ↪ Word) (K : Subgroup G) (R : Message c) (T : Transfer G)
    (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)), (BLSClosedAggregate.machine G c K R T pop Q t L M A).cost ≤
      k*(resources G c K R T pop Q t L M A+1)^e := by
  obtain ⟨K,d,h⟩ := BLSAggregateEnvelopeCost.total
  obtain ⟨C,e,c⟩ := componentBound
  obtain ⟨k,f,H⟩ := composeCosts K d C e
  refine ⟨k,f,?_⟩
  intro J _ _ G code sub msg tr pop Q t L M A
  let j := arg G code sub msg tr pop Q t L M A
  let x := resources G code sub msg tr pop Q t L M A
  have hj : BLSAggregateEnvelopeCost.size j ≤ C*(x+1)^e := c G code sub msg tr pop Q t L M A
  have ht := H x (BLSAggregateEnvelopeCost.size j) (BLSClosedDriver.machine (BLSAggregateEnvelopeCost.driver j).stages j.A).cost hj (h j)
  exact (congrArg Machine.cost (programEq G code sub msg tr pop Q t L M A)).trans_le ht
end Foundations.BLSAggregateTotal
