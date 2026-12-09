import Definitions.Def_Foundations_Impl_PRFMAC

open SigabaNeo Foundations

theorem Foundations.PRFMAC.secure (secBits secBits' keyLen inLen outLen : ℕ) :
    ∃ C : ℕ, ∀ f : Impl PRF.sig, PRF.WellFormed
        (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
      ∃ impl : Impl MAC.sig,
        PRFMAC.IsPRFMacImpl (PRFMAC.params secBits keyLen inLen)
          (PRFMAC.prfParams secBits' keyLen inLen outLen) f impl ∧
        MAC.cost impl ≤ C * PRF.cost f ∧
        MAC.Correct (PRFMAC.params secBits keyLen inLen) impl ∧
        ∀ R : ℕ, (∀ A : Machine 1, ∃ B : Machine 1,
            PRFMAC.ReductionLaw (PRFMAC.params secBits keyLen inLen)
              (PRFMAC.prfParams secBits' keyLen inLen outLen) A B ∧
              B.cost ≤ R * A.cost) →
          PRF.Secure (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
          2 ^ (2 * secBits + 2) * R ≤ 2 ^ secBits' → secBits + 1 ≤ outLen →
          MAC.Secure (PRFMAC.params secBits keyLen inLen) impl := by
  sorry
