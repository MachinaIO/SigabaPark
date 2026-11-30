import Definitions.Def_Foundations_Impl_GGM_RedEnc

open SigabaNeo Foundations

/-- Uniform form of `Foundations.GGM.handler_exists`: the handler routines of the GGM reduction
(Boneh–Shoup Theorem 4.10) with the constant `c · size^D`, `c`, `D`, `d` chosen before the
parameters, `size = |paramsWord p| + ell + 2^t₁ + 1`. -/
theorem Foundations.GGM.handler_exists_uniform :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      GGM.HandlerSpec p ell t1 (c * ((PRG.paramsWord p).length + ell + 2 ^ t1 + 1) ^ D) d := by
  sorry
