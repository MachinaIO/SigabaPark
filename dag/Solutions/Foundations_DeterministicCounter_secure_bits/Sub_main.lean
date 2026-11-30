import Definitions.Def_Foundations_DeterministicCounterSecurity

open SigabaNeo Foundations Foundations.DeterministicCounter Foundations.DeterministicCounter.Security Foundations.PRFOutputBlocks

theorem solution (u s v w k n t : ℕ) (ht : t ≤ 2^n) (E : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct (PRPSwitch.bcParams w k n) E)
    (hs : BlockCipher.Secure (PRPSwitch.bcParams w k n) E)
    (hswitch : 2^(v+2)*PRPSwitch.redC v k n ≤ 2^w) (hn : 2*v+3 ≤ n)
    (hgen : 2^s*Reduction.factor s (PRPSwitch.prfParams v k n) t (counters n t ht) ≤ 2^v)
    (hcipher : 2^(u+2)*(2*StreamCipher.ReductionUniform.redK*
      (u+s+k+t*n+1)^StreamCipher.ReductionUniform.redD) ≤ 2^s) :
    Cipher.SemanticallySecure (StreamCipher.params u k (t*n))
      (cipher u s (PRPSwitch.prfParams v k n) (PRPSwitch.prfImpl w v k n E) t ht) := by
  exact Security.secure_bits u s v w k n t ht E hc hs hswitch hn hgen hcipher
