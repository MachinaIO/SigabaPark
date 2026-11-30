import Definitions.Def_Foundations_HashSign_HMain

open SigabaNeo Foundations

theorem Foundations.HashSign.hHandler_exists (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    ∃ c d : ℕ, HashSignH.HandlerSpec secBits pS pH c d := by
  sorry
