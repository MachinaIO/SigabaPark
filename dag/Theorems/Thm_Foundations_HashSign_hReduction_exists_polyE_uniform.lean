import Definitions.Def_Foundations_Impl_HashSign

open SigabaNeo Foundations

/-- Uniform form of `Foundations.HashSign.hReduction_exists_polyE` (collision finder `B_H`,
Boneh–Shoup Theorem 13.1): the constants `K`, `D`, `d`, `e` are chosen before all parameters, and the
dependence on the parameters is the explicit polynomial factor `size^D`,
`size = secBits + |paramsWord pS| + |paramsWord pH| + 1`. -/
theorem Foundations.HashSign.hReduction_exists_polyE_uniform :
    ∃ K D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine,
      HashSign.HReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d * A.cost ^ e := by
  sorry
