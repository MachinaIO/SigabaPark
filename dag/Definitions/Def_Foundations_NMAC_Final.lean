import Definitions.Def_Foundations_Cascade_Final

/-!
# NMAC (Boneh–Shoup Theorem 6.7): the node statement from the uniform statement

Boneh–Shoup (v0.6), Theorem 6.7 (p. 233). `NMAC.secure_node_of` derives the statement of the node
`Foundations.NMAC.secure` (constants after `κ, n, ℓ, fpad`) from the uniform statement of
`Foundations.NMAC.secure_uniform` (constants before every parameter; the factor
`(λ + λ' + κ + n + ℓ + 1)` is split as `(κ + n + ℓ + 1) · (λ' + 1) · (λ + 1)` and
`(λ' + 1)^e ≤ 2^{e λ'}`).
-/

set_option linter.unusedVariables false

namespace Foundations.NMAC

open SigabaNeo

/-- **The node statement of Theorem 6.7** from the uniform one. -/
theorem secure_node_of
    (hU : ∃ C eI c e a : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n →
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsNMAC (NMAC.prfP secBits kappa n) ell secBits' fpad F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ eI ∧
        (PRF.Secure (NMAC.prfP secBits kappa n) f →
          2 ^ (a * secBits') * (c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ e) ≤
            2 ^ secBits →
          2 ^ (a * secBits') ≤ 2 ^ kappa →
          VarPRF.Secure (NMAC.nmacParams (NMAC.prfP secBits kappa n) ell secBits') impl))
    (kappa n ell : ℕ) (fpad : List Bool) (hpad : kappa + fpad.length = n) :
    ∃ C F a e : ℕ, ∀ (secBits secBits' : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsNMAC (NMAC.prfP secBits kappa n) ell secBits' fpad F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + 1) * PRF.cost f) ^ e ∧
        (PRF.Secure (NMAC.prfP secBits kappa n) f →
          2 ^ (a * secBits') * (F * ((secBits + 1) * PRF.cost f) ^ e) ≤ 2 ^ secBits →
          2 ^ (a * secBits') * (ell + 1) ≤ 2 ^ kappa →
          VarPRF.Secure (NMAC.nmacParams (NMAC.prfP secBits kappa n) ell secBits') impl) := by
  obtain ⟨C, eI, c, e, a, hU⟩ := hU
  refine ⟨C * (kappa + n + ell + 1) ^ eI, c * (kappa + n + ell + 1) ^ e, a + e, eI + e,
    fun secBits secBits' f F' hc hw => ?_⟩
  obtain ⟨impl, h1, h2, h3⟩ := hU kappa n ell secBits secBits' fpad f F' hpad hc hw
  have hcf := Cascade.one_le_prfCost f
  refine ⟨impl, h1, h2.trans ?_, fun hsec hpar hk => h3 hsec ?_ ?_⟩
  · have hb : 1 ≤ (secBits + secBits' + 1) * PRF.cost f := Nat.one_le_iff_ne_zero.mpr
      (by positivity)
    have hS : secBits + secBits' + kappa + n + ell + 1 ≤
        (kappa + n + ell + 1) * (secBits + secBits' + 1) := by nlinarith
    calc C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ eI
        ≤ C * ((kappa + n + ell + 1) * (secBits + secBits' + 1) * PRF.cost f) ^ eI := by
          gcongr
      _ = C * (kappa + n + ell + 1) ^ eI * ((secBits + secBits' + 1) * PRF.cost f) ^ eI := by
          rw [mul_assoc, mul_pow]; ring
      _ ≤ C * (kappa + n + ell + 1) ^ eI * ((secBits + secBits' + 1) * PRF.cost f) ^ (eI + e) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))
  · have hb : 1 ≤ (secBits + 1) * PRF.cost f := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hl : secBits' + 1 ≤ 2 ^ secBits' := Nat.lt_two_pow_self
    have hS : secBits + secBits' + kappa + n + ell + 1 ≤
        (secBits' + 1) * (kappa + n + ell + 1) * (secBits + 1) := by
      have hX : secBits + secBits' + 1 ≤ (secBits' + 1) * (secBits + 1) := by nlinarith
      calc secBits + secBits' + kappa + n + ell + 1
          ≤ (secBits + secBits' + 1) * (kappa + n + ell + 1) := by nlinarith
        _ ≤ (secBits' + 1) * (secBits + 1) * (kappa + n + ell + 1) :=
          Nat.mul_le_mul_right _ hX
        _ = _ := by ring
    calc 2 ^ (a * secBits') * (c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ e)
        ≤ 2 ^ (a * secBits') * (c *
          ((secBits' + 1) * (kappa + n + ell + 1) * (secBits + 1) * PRF.cost f) ^ e) := by
          gcongr
      _ = 2 ^ (a * secBits') * (secBits' + 1) ^ e * (c * (kappa + n + ell + 1) ^ e *
          ((secBits + 1) * PRF.cost f) ^ e) := by
          rw [show (secBits' + 1) * (kappa + n + ell + 1) * (secBits + 1) * PRF.cost f =
            (secBits' + 1) * ((kappa + n + ell + 1) * ((secBits + 1) * PRF.cost f)) by ring,
            mul_pow, mul_pow]
          ring
      _ ≤ 2 ^ (a * secBits') * (2 ^ secBits') ^ e * (c * (kappa + n + ell + 1) ^ e *
          ((secBits + 1) * PRF.cost f) ^ (eI + e)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl e))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega)))
      _ = 2 ^ ((a + e) * secBits') * (c * (kappa + n + ell + 1) ^ e *
          ((secBits + 1) * PRF.cost f) ^ (eI + e)) := by
          rw [← pow_mul, ← pow_add]
          congr 2
          ring
      _ ≤ 2 ^ secBits := hpar
  · calc 2 ^ (a * secBits') ≤ 2 ^ ((a + e) * secBits') :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
      _ ≤ 2 ^ ((a + e) * secBits') * (ell + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 ^ kappa := hk

end Foundations.NMAC
