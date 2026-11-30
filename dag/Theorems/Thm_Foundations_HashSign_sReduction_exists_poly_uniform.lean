import Definitions.Def_Foundations_Impl_HashSign

open SigabaNeo Foundations

/-- Uniform form of `Foundations.HashSign.sReduction_exists_poly` (signature adversary `B_S` with cost
linear in `cost A`), constants chosen before all parameters. Open, like the non-uniform node: the
inlining kits give costs polynomial, not linear, in `cost A` (see `Def_Foundations_HashSign_PowRed`). -/
theorem Foundations.HashSign.sReduction_exists_poly_uniform :
    ∃ K D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine 1,
      HashSign.SReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d * A.cost := by
  sorry
