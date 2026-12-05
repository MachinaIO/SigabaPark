import Definitions.Def_Foundations_DeterministicCounterMachine
import Definitions.Def_Foundations_PRFOutputBlocksSingle

open Foundations SigabaNeo Foundations.DeterministicCounter

theorem solution (u s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hg : 2^s * PRFOutputBlocks.Single.factor s p ≤ 2^p.secBits)
    (hc : 2^(u+2)*(2*StreamCipher.ReductionUniform.redK*
      (u+s+p.keyLen+1*p.outLen+1)^StreamCipher.ReductionUniform.redD) ≤ 2^s) :
    let ht : 1 ≤ 2^p.inLen := Nat.one_le_two_pow
    Cipher.SemanticallySecure (StreamCipher.params u p.keyLen (1*p.outLen)) (cipher u s p I 1 ht) := by
  apply secure_of_generator _ _ _ _ _ _ hf _ hc
  exact PRFOutputBlocks.Single.secure _ _ _ _ hf hs hg
