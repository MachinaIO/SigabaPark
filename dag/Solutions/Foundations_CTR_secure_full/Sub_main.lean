import Definitions.Def_Foundations_Impl_CTR
import Theorems.Thm_Foundations_CTR_secure
import Theorems.Thm_Foundations_CTR_reduction_exists

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ) :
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
  obtain ⟨R, hR⟩ := CTR.reduction_exists secBits secBits' keyLen blockLen outLen maxBlocks
  obtain ⟨K, d, hK⟩ := CTR.secure secBits secBits' keyLen blockLen outLen maxBlocks
  refine ⟨K, d, R, fun f hWF => ?_⟩
  obtain ⟨impl, h1, h2, h3, h4⟩ := hK f hWF
  exact ⟨impl, h1, h2, h3, fun hSec hRb hn => h4 R hR hSec hRb hn⟩
