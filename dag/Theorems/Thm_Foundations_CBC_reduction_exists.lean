import Definitions.Def_Foundations_Impl_CBC_Bound

open SigabaNeo Foundations

theorem Foundations.CBC.reduction_exists (secBits secBits' keyLen blockLen maxBlocks : ℕ) :
    ∃ R : ℕ, ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, CBC.ReductionLaw (CBC.params secBits keyLen blockLen maxBlocks)
        (PRPSwitch.bcParams secBits' keyLen blockLen) A b (B b)) ∧
      ∀ b, (B b).cost ≤ R * A.cost := by
  sorry
