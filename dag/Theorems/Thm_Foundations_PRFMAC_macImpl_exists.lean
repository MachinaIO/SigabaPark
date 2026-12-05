import Definitions.Def_Foundations_Impl_PRFMAC

open SigabaNeo Foundations

theorem Foundations.PRFMAC.macImpl_exists (secBits secBits' keyLen inLen outLen : ℕ) :
    ∃ C : ℕ, ∀ f : Impl PRF.sig, PRF.WellFormed
        (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
      ∃ impl : Impl MAC.sig,
        PRFMAC.IsPRFMacImpl (PRFMAC.params secBits keyLen inLen)
        (PRFMAC.prfParams secBits' keyLen inLen outLen) f impl ∧ MAC.cost impl ≤ C * PRF.cost f := by
  sorry
