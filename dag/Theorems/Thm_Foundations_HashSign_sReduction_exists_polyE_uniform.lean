import Definitions.Def_Foundations_Impl_HashSign

open SigabaNeo Foundations

/-- Uniform form of `Foundations.HashSign.sReduction_exists_polyE` (signature adversary `B_S`,
Boneh–Shoup Theorem 13.1): constants chosen before all parameters, parameter dependence `size^D`. -/
theorem Foundations.HashSign.sReduction_exists_polyE_uniform :
    ∃ K D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine 1,
      HashSign.SReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d * A.cost ^ e := by
  sorry
