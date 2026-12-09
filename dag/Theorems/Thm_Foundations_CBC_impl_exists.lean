import Definitions.Def_Foundations_Impl_CBC_Bound

open SigabaNeo Foundations

theorem Foundations.CBC.impl_exists (secBits secBits' keyLen blockLen maxBlocks : ℕ) :
    ∃ K d : ℕ, ∀ bc : Impl BlockCipher.sig,
      BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
      ∃ impl : Impl Cipher.sig,
        CBC.IsCBCImpl (CBC.params secBits keyLen blockLen maxBlocks)
          (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl ∧
        Cipher.cost impl ≤ K * BlockCipher.cost bc ^ d := by
  sorry
