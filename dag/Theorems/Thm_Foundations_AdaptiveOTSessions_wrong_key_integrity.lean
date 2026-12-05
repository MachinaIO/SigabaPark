import Definitions.Def_Foundations_AdaptiveOTWrongKey

open SigabaNeo Cslib Foundations Foundations.AdaptiveOTSessions
open scoped ENNReal

theorem Foundations.AdaptiveOTSessions.wrong_key_integrity (p : Cipher.Params) (I : Impl AE.sig) (hi : AE.CISecure p I) (c : W) :
    (2:ℝ)^p.secBits * prob (wrongKey p I c) (· = true) ≤ forgeryCost c.length := by
  sorry
