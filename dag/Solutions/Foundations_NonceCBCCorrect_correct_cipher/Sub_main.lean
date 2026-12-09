import Definitions.Def_Foundations_NonceCBCCorrect

open Foundations SigabaNeo Cslib 

theorem solution (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hf : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length) :
    NonceCipher.Correct (NonceCBCKeyWire.params s F q E) (NonceCBCCipher.impl s F q E L I B) := by
  exact NonceCBCCorrect.correct s F q E L I B hf hc ho ml md
