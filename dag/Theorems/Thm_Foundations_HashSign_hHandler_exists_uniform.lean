import Definitions.Def_Foundations_HashSign_HMain

open SigabaNeo Foundations

/-- Uniform form of `Foundations.HashSign.hHandler_exists`: the constant of the closed handler
machines of the collision finder `B_H` (Boneh–Shoup Theorem 13.1) is `c · size^D` with `c`, `D`, `d`
chosen before the parameters, `size = secBits + |paramsWord pS| + |paramsWord pH| + 1`. -/
theorem Foundations.HashSign.hHandler_exists_uniform :
    ∃ c D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params),
      HashSignH.HandlerSpec secBits pS pH (c * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D) d := by
  sorry
