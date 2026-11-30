import Definitions.Def_Foundations_Impl_CTR

open SigabaNeo Foundations

theorem Foundations.CTR.impl_exists (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ) :
    ∃ K d : ℕ, ∀ f : Impl PRF.sig,
      PRF.WellFormed (CTR.prfParams secBits' keyLen blockLen outLen) f →
      ∃ impl : Impl Cipher.sig,
        CTR.IsCTRImpl (CTR.params secBits keyLen outLen maxBlocks)
          (CTR.prfParams secBits' keyLen blockLen outLen) f impl ∧
        Cipher.cost impl ≤ K * PRF.cost f ^ d := by
  sorry
