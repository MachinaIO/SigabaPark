import Definitions.Def_Foundations_Impl_CBC_Bound

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen maxBlocks : ℕ)
    (bc : Impl BlockCipher.sig) (impl : Impl Cipher.sig)
    (h : CBC.IsCBCImpl (CBC.params secBits keyLen blockLen maxBlocks)
      (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl)
    (hC : BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc)
    (A : Machine 1) (B : Bool → Machine 1)
    (hB : ∀ b, CBC.ReductionLaw (CBC.params secBits keyLen blockLen maxBlocks)
      (PRPSwitch.bcParams secBits' keyLen blockLen) A b (B b)) :
    |outputsOne (CPACipher.cpaExp (CBC.params secBits keyLen blockLen maxBlocks)
        (Cipher.enc (CBC.params secBits keyLen blockLen maxBlocks) impl) false A) -
      outputsOne (CPACipher.cpaExp (CBC.params secBits keyLen blockLen maxBlocks)
        (Cipher.enc (CBC.params secBits keyLen blockLen maxBlocks) impl) true A)| ≤
      |CBC.bcAdv (PRPSwitch.bcParams secBits' keyLen blockLen) bc (B false)| +
        |CBC.bcAdv (PRPSwitch.bcParams secBits' keyLen blockLen) bc (B true)| +
        2 * (((maxBlocks * A.time).choose 2 * 2 + maxBlocks * A.time * maxBlocks : ℕ) /
          2 ^ blockLen : ℝ) :=
  CBC.cpaAdv_le_params secBits secBits' keyLen blockLen maxBlocks bc impl h hC A B hB
