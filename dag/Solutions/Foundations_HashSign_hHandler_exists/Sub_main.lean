import Definitions.Def_Foundations_HashSign_HHCost

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    ∃ c d : ℕ, HashSignH.HandlerSpec secBits pS pH c d :=
  ⟨HashSignHH.handK secBits pS pH, 32, HashSignHH.handlerSpec secBits pS pH⟩
