import Definitions.Def_Foundations_Impl_HashSign

open SigabaNeo Foundations

theorem Foundations.HashSign.sReduction_exists_poly (secBits : ℕ) (pS : Signature.Params)
    (pH : CRHash.Params) :
    ∃ K d : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine 1,
      HashSign.SReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (Signature.cost s + CRHash.cost hI) ^ d * A.cost := by
  sorry
