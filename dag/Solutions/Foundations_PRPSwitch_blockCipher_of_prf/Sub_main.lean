import Definitions.Def_Foundations_Impl_PRPSwitch

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen : ℕ) (impl : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct (PRPSwitch.bcParams secBits keyLen blockLen) impl)
    (f : Impl PRF.sig)
    (hf : ∀ k x : List Bool, k.length = keyLen → x.length = blockLen →
      PRF.eval (PRPSwitch.prfParams secBits' keyLen blockLen) f k x =
        BlockCipher.enc (PRPSwitch.bcParams secBits keyLen blockLen) impl k x)
    (hS : PRF.Secure (PRPSwitch.prfParams secBits' keyLen blockLen) f)
    (h1 : 2 ^ (secBits + 2) * PRPSwitch.redC' secBits keyLen blockLen ≤ 2 ^ secBits')
    (h2 : 2 * secBits + 3 ≤ blockLen) :
    BlockCipher.Secure (PRPSwitch.bcParams secBits keyLen blockLen) impl :=
  PRPSwitch.blockCipher_secure_of_prf secBits secBits' keyLen blockLen impl hC f hf hS h1 h2
