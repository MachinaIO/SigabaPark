import Definitions.Def_Foundations_HashSign_HPre

open SigabaNeo Foundations

theorem solution (pS : Signature.Params) (pH : CRHash.Params) :
    ∃ c d : ℕ, HashSignH.PreSpec pS pH c d :=
  ⟨HashSignPre.preK pS pH, 10, HashSignPre.preSpec pS pH⟩
