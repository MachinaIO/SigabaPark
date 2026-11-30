import Definitions.Def_Foundations_Impl_GGM_HMainP

open SigabaNeo Foundations

theorem solution :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      GGM.HandlerMachineSpec p ell t1 (c * ((PRG.paramsWord p).length + ell + 2 ^ t1 + 1) ^ D) d :=
  GGMGP.handlerMachine_uniform
