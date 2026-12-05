import Definitions.Def_Foundations_Impl_CBC_Bound

open SigabaNeo Foundations

theorem Foundations.CBC.secure_full_loop (secBits secBits' keyLen blockLen maxBlocks : ℕ) :
    ∃ K R : ℕ, ∀ bc : Impl BlockCipher.sig,
      BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
      ∃ impl : Impl Cipher.sig,
        CBC.IsCBCImpl (CBC.params secBits keyLen blockLen maxBlocks)
          (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl ∧
        Cipher.cost impl ≤ K * BlockCipher.cost bc ^ 6 ∧
        Cipher.Correct (CBC.params secBits keyLen blockLen maxBlocks) impl ∧
        (BlockCipher.Secure (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
          2 ^ (secBits + 4) * R ≤ 2 ^ secBits' →
          2 ^ (4 * secBits + 17) * maxBlocks ^ 4 ≤ 2 ^ (2 * blockLen) →
          CPACipher.CPASecure (CBC.params secBits keyLen blockLen maxBlocks) impl) := by
  sorry
