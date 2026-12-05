import Definitions.Def_Foundations_Impl_GGM_Uniform

open SigabaNeo Foundations

theorem solution :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (t1 : ℕ), GGM.PreSpec p t1 (c * ((PRG.paramsWord p).length + 2 ^ t1 + 1) ^ D) d :=
  GGMU.pre_uniform
