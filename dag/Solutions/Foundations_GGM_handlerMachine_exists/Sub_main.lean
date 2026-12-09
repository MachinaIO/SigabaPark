import Definitions.Def_Foundations_Impl_GGM_HMain

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (ell t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) :
    ∃ c d : ℕ, GGM.HandlerMachineSpec p ell t1 c d :=
  ⟨_, _, Foundations.GGMHM.handlerMachine_main p ell t1 hn⟩
