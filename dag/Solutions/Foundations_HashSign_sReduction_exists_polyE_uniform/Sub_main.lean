import Definitions.Def_Foundations_HashSign_Uniform

open SigabaNeo Foundations

theorem solution :
    ∃ K D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine 1,
      HashSign.SReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d * A.cost ^ e :=
  HashSignU.sReduction_uniform
