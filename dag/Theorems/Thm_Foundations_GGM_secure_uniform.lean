import Definitions.Def_Foundations_Impl_GGM_Secure

open SigabaNeo Foundations

/-- Uniform form of `Foundations.GGM.secure` (Boneh–Shoup Theorem 4.10, the GGM tree PRF).

The loss factor `F`, its degree `D` and the exponent `e` (which multiplies `λ'`) are chosen
**before** `p`, `ell`, `λ'`, `t₁`, so none of them can depend on the security levels (in
`Foundations.GGM.secure` they could, e.g. `F := 2^p.secBits`). The parameter dependence is the
explicit factor `size^D`, `size = |paramsWord p| + ell + 2^t₁ + λ' + 1` (security levels and lengths
in unary); the cost of the implementation is the named factor `GGM.ggmC p ell λ'` (efficiency only).

**Non-vacuity.** For fixed `F`, `D`, `e` the condition holds as soon as
`p.secBits ≥ (e + 2) λ' + 2 t₁ + 2 + log F + D log size + e log (cost g)`, e.g. for `λ' ≤ k/(e+3)`
when `p.secBits = k`, `ell ≤ 2^{t₁} ≤ k`, the lengths and `cost g` are polynomial in `k` and `k`
is large. -/
theorem Foundations.GGM.secure_uniform :
    ∃ F D e : ℕ, ∀ (p : PRG.Params) (ell secBits' t1 : ℕ), p.outLen = 2 * p.seedLen →
      ell ≤ 2 ^ t1 →
      ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      PRG.WellFormed p g →
      ∃ impl : Impl PRF.sig,
        GGM.IsGGM p ell secBits' f impl ∧
        PRF.cost impl ≤ GGM.ggmC p ell secBits' * PRG.cost g ^ 6 ∧
        PRF.WellFormed (GGM.prfParams p ell secBits') impl ∧
        (PRG.Secure p g →
          2 ^ ((e + 2) * secBits' + 2 * t1 + 2) *
              (F * ((PRG.paramsWord p).length + ell + 2 ^ t1 + secBits' + 1) ^ D * PRG.cost g ^ e) ≤ 2 ^ p.secBits →
          PRF.Secure (GGM.prfParams p ell secBits') impl) := by
  sorry
