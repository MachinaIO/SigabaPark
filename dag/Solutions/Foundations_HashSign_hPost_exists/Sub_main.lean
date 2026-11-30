import Definitions.Def_Foundations_HashSign_HPMach

open SigabaNeo Foundations

theorem solution (pH : CRHash.Params) :
    ∃ c d : ℕ, HashSignH.PostSpec pH c d :=
  ⟨HashSignHQ.postK pH, 28, HashSignHQ.postSpec pH⟩
