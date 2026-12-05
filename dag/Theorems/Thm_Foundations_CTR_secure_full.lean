import Definitions.Def_Foundations_Impl_CTR

open SigabaNeo Foundations

theorem Foundations.CTR.secure_full (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ) :
    ∃ K d R : ℕ, ∀ f : Impl PRF.sig,
      PRF.WellFormed (CTR.prfParams secBits' keyLen blockLen outLen) f →
      ∃ impl : Impl Cipher.sig,
        CTR.IsCTRImpl (CTR.params secBits keyLen outLen maxBlocks)
          (CTR.prfParams secBits' keyLen blockLen outLen) f impl ∧
        Cipher.cost impl ≤ K * PRF.cost f ^ d ∧
        Cipher.Correct (CTR.params secBits keyLen outLen maxBlocks) impl ∧
        (PRF.Secure (CTR.prfParams secBits' keyLen blockLen outLen) f →
          2 ^ (secBits + 4) * R ≤ 2 ^ secBits' →
          2 ^ (4 * secBits + 15) * maxBlocks ^ 2 ≤ 2 ^ (2 * blockLen) →
          CPACipher.CPASecure (CTR.params secBits keyLen outLen maxBlocks) impl) := by
  sorry
