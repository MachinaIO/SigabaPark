import Definitions.Def_Foundations_Impl_HashSign

open SigabaNeo Foundations

/-- Uniform form of `Foundations.HashSign.secure_full_poly` (Boneh–Shoup Theorem 13.1, hash-and-sign).

All constants are chosen **before** `secBits`, `pS`, `pH`, so the loss factor `R`
cannot depend on the security levels (in `secure_full_poly` it could, e.g. `R := 2^pS.secBits`).
The parameter dependence of the costs is the explicit polynomial factor `size^D`, where
`size = secBits + |paramsWord pS| + |paramsWord pH| + 1` is the length of the parameter words
(security levels and message lengths are written in unary).

**Non-vacuity.** For fixed constants the two conditions `2^(λ + 1) · R · size^D · c^d ≤ 2^λ_S`
(and `≤ 2^λ_H`) hold for all large levels: e.g. with `λ_S = λ_H = k`, parameter words of length
`O(k)` and `c = cost s + cost hI ≤ k^a`, they hold as soon as
`λ + 1 + log R + D log size + d a log k ≤ k`, i.e. for all `λ` up to `k − O(log k)`. -/
theorem Foundations.HashSign.secure_full_poly_uniform :
    ∃ K R D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      HashSign.IsHashSignImpl secBits pS pH s hI impl ∧
      Signature.cost impl ≤ K * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d ∧
      (CRHash.WellDefined pH hI → HashSign.DigestIsMsg pS pH → Signature.Correct pS s →
        Signature.Correct (HashSign.params secBits pH) impl) ∧
      (CRHash.WellDefined pH hI → HashSign.DigestIsMsg pS pH →
        Signature.Secure pS s → CRHash.CollisionResistant pH hI →
        2 ^ (secBits + 1) * (R * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pS.secBits →
        2 ^ (secBits + 1) * (R * (secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1) ^ D * (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pH.secBits →
        Signature.Secure (HashSign.params secBits pH) impl) := by
  sorry
