import Definitions.Def_Foundations_HashSign_SCost3

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    ∃ K d e : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine 1,
      HashSign.SReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (Signature.cost s + CRHash.cost hI) ^ d * A.cost ^ e :=
  HashSignS.sReduction_exists_polyE_proof secBits pS pH
