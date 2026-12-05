import Definitions.Def_Foundations_HashSign_HMain

open SigabaNeo Foundations

/-- Uniform form of `Foundations.HashSign.hPre_exists`: the preparation machines of `B_H` with the
constant `c · (|paramsWord pS| + |paramsWord pH| + 1)^D`, `c`, `D`, `d` chosen before `pS`, `pH`. -/
theorem Foundations.HashSign.hPre_exists_uniform :
    ∃ c D d : ℕ, ∀ (pS : Signature.Params) (pH : CRHash.Params),
      HashSignH.PreSpec pS pH (c * ((Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D) d := by
  sorry
