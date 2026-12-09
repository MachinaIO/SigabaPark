import Definitions.Def_Foundations_Impl_GGM_RedEnc

open SigabaNeo Foundations

theorem Foundations.GGM.handler_exists (p : PRG.Params) (ell t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) :
    ∃ c d : ℕ, GGM.HandlerSpec p ell t1 c d := by
  sorry
