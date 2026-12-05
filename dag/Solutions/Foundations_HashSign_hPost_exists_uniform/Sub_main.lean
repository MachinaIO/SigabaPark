import Definitions.Def_Foundations_HashSign_Uniform

open SigabaNeo Foundations

theorem solution :
    ∃ c D d : ℕ, ∀ pH : CRHash.Params, HashSignH.PostSpec pH (c * ((CRHash.paramsWord pH).length + 1) ^ D) d :=
  HashSignU.hPost_uniform
