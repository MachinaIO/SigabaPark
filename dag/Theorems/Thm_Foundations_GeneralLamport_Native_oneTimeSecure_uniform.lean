import Definitions.Def_Foundations_GeneralLamportRedEnd

open SigabaNeo Foundations Foundations.GeneralLamport.Native

theorem Foundations.GeneralLamport.Native.oneTimeSecure_uniform :
    ∃ C d : ℕ,∀ a : Config,
      PRF.Secure a.p a.I →
      IterOneWay.OneWayOnIterates (Lamport.owParams a.level a.p.outLen) a.g →
      4*((2:ℝ)^a.q.secBits)^2*(C*(a.resources.size+1)^d : ℕ) ≤ 2^a.p.secBits →
      2*(2:ℝ)^a.q.secBits*a.ids.length*(C*(a.resources.size+1)^d : ℕ) ≤ 2^a.level →
      Signature.QTimeSecure 1 a.q a.impl := by
  sorry
