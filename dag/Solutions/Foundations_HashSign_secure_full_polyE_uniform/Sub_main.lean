import Definitions.Def_Foundations_HashSign_Uniform
import Theorems.Thm_Foundations_HashSign_impl_exists_poly_uniform
import Theorems.Thm_Foundations_HashSign_sReduction_exists_polyE_uniform
import Theorems.Thm_Foundations_HashSign_hReduction_exists_polyE_uniform

open SigabaNeo Foundations

theorem solution :
    ∃ K R D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      HashSign.IsHashSignImpl secBits pS pH s hI impl ∧
      Signature.cost impl ≤ K * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d ∧
      (CRHash.WellDefined pH hI → HashSign.DigestIsMsg pS pH → Signature.Correct pS s →
        Signature.Correct (HashSign.params secBits pH) impl) ∧
      (CRHash.WellDefined pH hI → HashSign.DigestIsMsg pS pH →
        Signature.Secure pS s → CRHash.CollisionResistant pH hI →
        2 ^ (e * secBits + 1) * (R * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pS.secBits →
        2 ^ (e * secBits + 1) * (R * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pH.secBits →
        Signature.Secure (HashSign.params secBits pH) impl) :=
  HashSignU.secure_full_polyE_uniform_of HashSign.impl_exists_poly_uniform
    HashSign.sReduction_exists_polyE_uniform HashSign.hReduction_exists_polyE_uniform
