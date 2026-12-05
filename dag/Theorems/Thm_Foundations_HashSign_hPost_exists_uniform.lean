import Definitions.Def_Foundations_HashSign_HMain

open SigabaNeo Foundations

/-- Uniform form of `Foundations.HashSign.hPost_exists`: the post-processing machines of `B_H` with
the constant `c · (|paramsWord pH| + 1)^D`, `c`, `D`, `d` chosen before `pH`. -/
theorem Foundations.HashSign.hPost_exists_uniform :
    ∃ c D d : ℕ, ∀ pH : CRHash.Params, HashSignH.PostSpec pH (c * ((CRHash.paramsWord pH).length + 1) ^ D) d := by
  sorry
