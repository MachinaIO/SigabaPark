import Definitions.Def_Foundations_AdaptiveOTUnopened

open SigabaNeo Cslib Foundations Foundations.AdaptiveOTSessions
open scoped ENNReal

theorem solution (p : Cipher.Params) (I : Impl AE.sig) (hc : Cipher.SemanticallySecure p (cipher I))
    {n : ℕ} (msgs : Fin n → W) (m v : W) (hm : Cipher.IsMsg p m) (hv : Cipher.IsMsg p v)
    (hl : m.length=v.length) (A : Machine) :
    |A.acceptProb (exposed p I m msgs) - A.acceptProb (exposed p I v msgs)| ≤
      Real.sqrt ((CipherFixedQuery.factor (cipher I) m.length : ℝ)*
        (testBudget (I.machine AE.Alg.enc).time (sideBound n p.keyLen (I.machine AE.Alg.enc).time)*A.cost)/2^p.secBits) := by
  exact Foundations.AdaptiveOTSessions.exposed_bound p I hc msgs m v hm hv hl A
