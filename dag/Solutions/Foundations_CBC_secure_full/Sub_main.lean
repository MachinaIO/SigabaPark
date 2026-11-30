import Definitions.Def_Foundations_Impl_CBC_Bound
import Theorems.Thm_Foundations_CBC_secure
import Theorems.Thm_Foundations_CBC_reduction_exists

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen maxBlocks : ℕ) :
    ∃ K d R : ℕ, ∀ bc : Impl BlockCipher.sig,
      BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
      ∃ impl : Impl Cipher.sig,
        CBC.IsCBCImpl (CBC.params secBits keyLen blockLen maxBlocks)
          (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl ∧
        Cipher.cost impl ≤ K * BlockCipher.cost bc ^ d ∧
        Cipher.Correct (CBC.params secBits keyLen blockLen maxBlocks) impl ∧
        (BlockCipher.Secure (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
          2 ^ (secBits + 4) * R ≤ 2 ^ secBits' →
          2 ^ (4 * secBits + 17) * maxBlocks ^ 4 ≤ 2 ^ (2 * blockLen) →
          CPACipher.CPASecure (CBC.params secBits keyLen blockLen maxBlocks) impl) := by
  obtain ⟨R, hR⟩ := CBC.reduction_exists secBits secBits' keyLen blockLen maxBlocks
  obtain ⟨K, d, hK⟩ := CBC.secure secBits secBits' keyLen blockLen maxBlocks
  refine ⟨K, d, R, fun bc hC => ?_⟩
  obtain ⟨impl, h1, h2, h3, h4⟩ := hK bc hC
  exact ⟨impl, h1, h2, h3, fun hSec hRb hn => h4 R hR hSec hRb hn⟩
