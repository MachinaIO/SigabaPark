import Definitions.Def_Foundations_BLSAggregateChargeFacts
import Definitions.Def_Foundations_BLSAggregateSumCharges
namespace Foundations.BLSAggregateTotal
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateHost MerkleBounds
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
attribute [local irreducible] BLSAggregateSetup.machine BLSAggregatePost.machine BLSAggregatePublic.port
  BLSAggregateEnvelopeCost.size BLSAggregateSetupCost.size BLSAggregateReplyCost.size BLSAggregateFoldCostBase.size resources
theorem componentBound : ∃ k e : ℕ, ∀ {J : Type} [Fintype J] [DecidableEq J]
    (G : Certified.Params) (c : J ↪ Word) (K : Subgroup G) (R : Message c) (T : Transfer G)
    (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)), BLSAggregateEnvelopeCost.size (arg G c K R T pop Q t L M A) ≤
      k*(resources G c K R T pop Q t L M A+1)^e := by
  obtain ⟨k₁,d₁,h₁⟩ := BLSAggregateSetupCost.total
  obtain ⟨k₂,d₂,h₂⟩ := BLSAggregatePublicCost.uniform
  obtain ⟨k₃,d₃,h₃⟩ := BLSAggregatePostCost.uniform
  obtain ⟨k,e,h⟩ := combined k₁ d₁ k₂ d₂ k₃ d₃
  refine ⟨k,e,?_⟩
  intro J _ _ G c K R T pop Q t L M A
  let j := arg G c K R T pop Q t L M A
  let x := resources G c K R T pop Q t L M A
  obtain ⟨base,hi,hp,hf⟩ := sizes G c K R T pop Q t L M A
  have install : j.install.cost ≤ powBudget k₁ d₁ x := by
    rw [show j.install=_ from installEq G c K R T pop Q t L M A]
    exact (h₁ (init G Q t L) pop).trans (budgetMono k₁ d₁ hi)
  have finish : j.finish.cost ≤ powBudget k₃ d₃ x := by
    rw [show j.finish=_ from finishEq G c K R T pop Q t L M A]
    exact (h₃ G c K R T pop Q t L (dict A.time M) (A.time+1) M (packet G Q L A.time)).trans (budgetMono k₃ d₃ hf)
  have port (o : Fin (ops pop)) : (j.port o).cost ≤ powBudget k₂ d₂ x := by
    rw [show j.port o=_ from portEq G c K R T pop Q t L M A o]
    exact (h₂ G c K R pop Q t L (count A.time+1) (packet G Q L A.time) o).trans (budgetMono k₂ d₂ hp)
  exact (sumBound j x (powBudget k₁ d₁ x) (powBudget k₃ d₃ x) (powBudget k₂ d₂ x) base install finish port).trans (h x)
end Foundations.BLSAggregateTotal
