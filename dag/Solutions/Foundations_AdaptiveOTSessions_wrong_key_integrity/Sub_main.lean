import Definitions.Def_Foundations_AdaptiveOTWrongKey

open SigabaNeo Cslib Foundations Foundations.AdaptiveOTSessions
open scoped ENNReal

theorem solution (p : Cipher.Params) (I : Impl AE.sig) (hi : AE.CISecure p I) (c : W) :
    (2:ℝ)^p.secBits * prob (wrongKey p I c) (· = true) ≤ forgeryCost c.length := by
  exact Foundations.AdaptiveOTSessions.wrong_key_bits p I hi c
