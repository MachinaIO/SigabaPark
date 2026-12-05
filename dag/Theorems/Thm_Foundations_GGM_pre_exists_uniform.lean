import Definitions.Def_Foundations_Impl_GGM_RedEnc

open SigabaNeo Foundations

/-- Uniform form of `Foundations.GGM.pre_exists`: the preparation machines of the GGM reduction with
the constant `c · (|paramsWord p| + 2^t₁ + 1)^D`, `c`, `D`, `d` chosen before `p` and `t₁`. -/
theorem Foundations.GGM.pre_exists_uniform :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (t1 : ℕ), GGM.PreSpec p t1 (c * ((PRG.paramsWord p).length + 2 ^ t1 + 1) ^ D) d := by
  sorry
