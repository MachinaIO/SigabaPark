import Definitions.Def_Foundations_Impl_HashSign

open SigabaNeo Foundations

/-- Uniform form of `Foundations.HashSign.impl_exists_poly`: the machines of hash-and-sign with cost
`K · size^D · (cost s + cost hI)^d`, `K`, `D`, `d` chosen before all parameters. -/
theorem Foundations.HashSign.impl_exists_poly_uniform :
    ∃ K D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      HashSign.IsHashSignImpl secBits pS pH s hI impl ∧
        Signature.cost impl ≤ K * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d := by
  sorry
