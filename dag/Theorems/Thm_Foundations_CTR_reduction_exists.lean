import Definitions.Def_Foundations_Impl_CTR

open SigabaNeo Foundations

theorem Foundations.CTR.reduction_exists (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ) :
    ∃ R : ℕ, ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, CTR.ReductionLaw (CTR.params secBits keyLen outLen maxBlocks)
        (CTR.prfParams secBits' keyLen blockLen outLen) A b (B b)) ∧
      ∀ b, (B b).cost ≤ R * A.cost := by
  sorry
