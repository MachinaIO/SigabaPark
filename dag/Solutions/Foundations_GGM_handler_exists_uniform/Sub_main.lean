import Definitions.Def_Foundations_Impl_GGM_Uniform
import Theorems.Thm_Foundations_GGM_routine_of_machine
import Theorems.Thm_Foundations_GGM_handlerMachine_exists_uniform

open SigabaNeo Foundations

theorem solution :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      GGM.HandlerSpec p ell t1 (c * ((PRG.paramsWord p).length + ell + 2 ^ t1 + 1) ^ D) d :=
  by
  obtain ⟨c₁, d₁, hR⟩ := GGM.routine_of_machine
  exact GGMU.handler_uniform_of hR GGM.handlerMachine_exists_uniform
