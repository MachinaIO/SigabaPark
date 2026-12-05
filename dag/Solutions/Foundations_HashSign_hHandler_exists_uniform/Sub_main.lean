import Definitions.Def_Foundations_HashSign_Uniform

open SigabaNeo Foundations

theorem solution :
    ∃ c D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params),
      HashSignH.HandlerSpec secBits pS pH (c * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D) d :=
  HashSignU.hHandler_uniform
