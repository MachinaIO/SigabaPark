import Definitions.Def_Foundations_Impl_PRFMAC

open SigabaNeo Foundations

theorem Foundations.PRFMAC.reduction_exists (secBits secBits' keyLen inLen outLen : ℕ) :
    ∃ C : ℕ, ∀ A : Machine 1, ∃ B : Machine 1,
      PRFMAC.ReductionLaw (PRFMAC.params secBits keyLen inLen)
        (PRFMAC.prfParams secBits' keyLen inLen outLen) A B ∧ B.cost ≤ C * A.cost := by
  sorry
