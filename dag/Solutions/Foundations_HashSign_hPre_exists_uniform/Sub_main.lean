import Definitions.Def_Foundations_HashSign_Uniform

open SigabaNeo Foundations

theorem solution :
    ∃ c D d : ℕ, ∀ (pS : Signature.Params) (pH : CRHash.Params),
      HashSignH.PreSpec pS pH (c * ((Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D) d :=
  HashSignU.hPre_uniform
