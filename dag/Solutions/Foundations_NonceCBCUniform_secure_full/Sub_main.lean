import Definitions.Def_Foundations_NonceCBCUniform

open Foundations SigabaNeo Cslib Foundations.NonceCBCHybrids Foundations.NonceCBCUniform

theorem solution (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hw : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (hk : E.keyLen=q.keyLen)
    (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length)
    (hf : PRF.Secure F I) (he : BlockCipher.Secure q B)
    (hstat : 9*(2:ℝ)^s*(stat q.blockLen L (2^s))^2≤1)
    (hprf : 36*2^s*NonceCBCMaskHost.workload (NonceCBCKeyWire.params s F q E) E q L (2^s) (B.machine BlockCipher.Alg.enc).cost (2^s)≤2^F.secBits)
    (hbc : 36*2^s*blockBudget (NonceCBCKeyWire.params s F q E) E q.blockLen L (2^s) ((CBCChain.impl E q L B).machine Cipher.Alg.enc).cost (2^s)≤2^q.secBits) :
    NonceCipher.NCPASecure (NonceCBCKeyWire.params s F q E) (NonceCBCCipher.impl s F q E L I B) := by
  exact NonceCBCUniform.secure s F q E L I B hw hc ho hk ml md hf he hstat hprf hbc
