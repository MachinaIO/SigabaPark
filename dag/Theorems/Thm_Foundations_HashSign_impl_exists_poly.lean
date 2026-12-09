import Definitions.Def_Foundations_Impl_HashSign

open SigabaNeo Foundations

theorem Foundations.HashSign.impl_exists_poly (secBits : ℕ) (pS : Signature.Params)
    (pH : CRHash.Params) :
    ∃ K d : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      HashSign.IsHashSignImpl secBits pS pH s hI impl ∧
        Signature.cost impl ≤ K * (Signature.cost s + CRHash.cost hI) ^ d := by
  sorry
