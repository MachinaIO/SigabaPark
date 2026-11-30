import Definitions.Def_Foundations_AdaptiveOTIdealFunction

open SigabaNeo Cslib Foundations Foundations.AdaptiveOTSessions
open scoped ENNReal

theorem solution {n l : ℕ} (p : Cipher.Params) (I : Impl AE.sig) (e : Fin (n+1) ↪ (Fin l → Bool))
    (hc : Cipher.SemanticallySecure p (cipher I)) (msgs : Fin n → W) (m v : W)
    (hm : Cipher.IsMsg p m) (hv : Cipher.IsMsg p v) (hl : m.length=v.length) (A : Machine) :
    |A.acceptProb (functionView p I e m msgs) - A.acceptProb (functionView p I e v msgs)| ≤
    Real.sqrt ((CipherFixedQuery.factor (cipher I) m.length : ℝ)*
      (testBudget (I.machine AE.Alg.enc).time (sideBound n p.keyLen (I.machine AE.Alg.enc).time)*A.cost)/2^p.secBits) := by
  exact Foundations.AdaptiveOTSessions.function_bound p I e hc msgs m v hm hv hl A
