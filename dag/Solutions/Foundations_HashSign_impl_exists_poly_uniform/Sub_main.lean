import Definitions.Def_Foundations_HashSign_Uniform

open SigabaNeo Foundations

theorem solution :
    ∃ K D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      HashSign.IsHashSignImpl secBits pS pH s hI impl ∧
        Signature.cost impl ≤ K * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d :=
  HashSignU.impl_uniform
