import Definitions.Def_Foundations_Impl_GGM_Handler
import Theorems.Thm_Foundations_GGM_routine_of_machine
import Theorems.Thm_Foundations_GGM_handlerMachine_exists

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (ell t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) :
    ∃ c d : ℕ, GGM.HandlerSpec p ell t1 c d := by
  obtain ⟨c₁, d₁, hR⟩ := GGM.routine_of_machine
  obtain ⟨c₂, d₂, hM⟩ := GGM.handlerMachine_exists p ell t1 hn
  exact GGM.handlerSpec_of_specs p ell t1 hR hM
