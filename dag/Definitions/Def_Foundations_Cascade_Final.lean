import Definitions.Def_Foundations_Cascade_Secure

/-!
# The cascade is a prefix-free secure PRF (Boneh–Shoup Theorem 6.4): uniform statements

Boneh–Shoup (v0.6), Theorem 6.4 (p. 229). This file assembles

* a machine of the cascade (the form of the open node `Foundations.Cascade.impl_exists`:
  laws `IsCascade` and `PRF.cost ≤ C · ((λ + λ' + κ + n + ℓ + 1) · cost F)^{e_I}`), and
* reductions with the law `Cascade.ReductionLaw` (the form of the open node
  `Foundations.Cascade.reduction_exists`: `cost B ≤ c · ((λ + λ' + κ + n + ℓ + t₁ + 1) · cost F ·
  cost A)^e`),

with the hybrid argument `pfSecure_of_reductionLaw`, into

* `pfSecure_uniform_of`: **Theorem 6.4 with uniform constants**: there are `C, e_I, c, e` (chosen
  before every parameter) such that for all `κ, n, ℓ, λ, λ'` and every `F` computing `F'`, the
  cascade machine has the laws and the cost bound, and is prefix-free secure with `λ'` bits as soon
  as `F` is secure with `λ` bits and

    `2^{(e + 2) λ'} · 16 (ℓ + 1)² · c · ((λ + λ' + κ + n + 3ℓ + 2) · cost F)^e ≤ 2^λ`.

  This is not vacuous: for fixed `c, e`, a PRF with `λ` bits and parameters polynomial in `λ`
  satisfies it with `λ' ≈ (λ − O(log λ)) / (e + 2)`. The factor `(ℓ + 1)²` is the square of the
  book's loss `ℓ` (the loss `Q` is absorbed by the cost of `A`, `GGM.bits_core`).
* `pfSecure_node_of`: the statement of the node `Foundations.NMAC.cascade_pfSecure` (constants
  after `κ, n, ℓ`), from the uniform one.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Foundations.Cascade

open SigabaNeo NMAC

theorem one_le_prfCost (f : Impl PRF.sig) : 1 ≤ PRF.cost f :=
  (f.machine PRF.Alg.eval).one_le_cost

/-- **Theorem 6.4 with uniform constants**, given the machine of the cascade and the reductions. -/
theorem pfSecure_uniform_of
    (hI : ∃ C e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      Computes (prfP secBits kappa n) f F' → PRF.WellFormed (prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, IsCascade (prfP secBits kappa n) ell secBits' F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ e)
    (hR : ∃ c e : ℕ, ∀ (kappa n ell secBits secBits' t1 : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      Computes (prfP secBits kappa n) f F' → PRF.WellFormed (prfP secBits kappa n) f →
      ∀ A : Machine 1, ∃ B : Machine 1,
        ReductionLaw (prfP secBits kappa n) ell secBits' F' t1 (Nat.log 2 A.time + 1) A B ∧
          B.cost ≤ c * ((secBits + secBits' + kappa + n + ell + t1 + 1) * PRF.cost f * A.cost) ^ e) :
    ∃ C eI c e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      Computes (prfP secBits kappa n) f F' → PRF.WellFormed (prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, IsCascade (prfP secBits kappa n) ell secBits' F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ eI ∧
        (PRF.Secure (prfP secBits kappa n) f →
          2 ^ ((e + 2) * secBits') * (16 * (ell + 1) ^ 2 * c *
            ((secBits + secBits' + kappa + n + 3 * ell + 2) * PRF.cost f) ^ e) ≤ 2 ^ secBits →
          PrefixFreePRF.PrefixFreeSecure (cascadeParams (prfP secBits kappa n) ell secBits')
            impl) := by
  obtain ⟨C, eI, hI⟩ := hI
  obtain ⟨c, e, hR⟩ := hR
  refine ⟨C, eI, c, e, fun kappa n ell secBits secBits' f F' hc hw => ?_⟩
  obtain ⟨impl, h1, h2⟩ := hI kappa n ell secBits secBits' f F' hc hw
  refine ⟨impl, h1, h2, fun hsec hpar => ?_⟩
  set t1 := Nat.log 2 ell + 1 with ht1def
  have hlog : Nat.log 2 ell ≤ ell := by
    rcases Nat.eq_zero_or_pos ell with h | h
    · simp [h]
    · exact (Nat.lt_two_pow_self).le.trans (Nat.pow_log_le_self 2 h.ne')
  obtain ⟨hell, ht1⟩ := GGM.log_bounds ell (ell + 1) (by omega) (by omega)
  have ht1' : t1 < 2 ^ t1 := Nat.lt_two_pow_self
  set S0 := secBits + secBits' + kappa + n + 3 * ell + 2
  refine pfSecure_of_reductionLaw secBits kappa n ell secBits' t1 e
    (c * (S0 * PRF.cost f) ^ e) hell f F' hc (length_of_computes _ f F' hc hw rfl) hsec impl h1
    (fun A => ?_) ?_
  · obtain ⟨B, hB, hcost⟩ := hR kappa n ell secBits secBits' t1 f F' hc hw A
    refine ⟨B, hB, hcost.trans ?_⟩
    have hS : secBits + secBits' + kappa + n + ell + t1 + 1 ≤ S0 := by omega
    calc c * ((secBits + secBits' + kappa + n + ell + t1 + 1) * PRF.cost f * A.cost) ^ e
        ≤ c * (S0 * PRF.cost f * A.cost) ^ e := by gcongr
      _ = c * (S0 * PRF.cost f) ^ e * A.cost ^ e := by rw [mul_pow]; ring
  · have h4 : 2 ^ (2 * t1 + 2) ≤ 16 * (ell + 1) ^ 2 := by
      rw [show 2 * t1 + 2 = t1 * 2 + 2 by ring, pow_add, pow_mul]
      nlinarith [ht1]
    calc 2 ^ ((e + 2) * secBits' + 2 * t1 + 2) * (c * (S0 * PRF.cost f) ^ e)
        = 2 ^ ((e + 2) * secBits') * (2 ^ (2 * t1 + 2) * c * (S0 * PRF.cost f) ^ e) := by
          rw [show (e + 2) * secBits' + 2 * t1 + 2 = (e + 2) * secBits' + (2 * t1 + 2) by ring,
            pow_add]
          ring
      _ ≤ 2 ^ ((e + 2) * secBits') * (16 * (ell + 1) ^ 2 * c * (S0 * PRF.cost f) ^ e) := by
          gcongr
      _ ≤ 2 ^ secBits := hpar

/-- **The node statement** (`Foundations.NMAC.cascade_pfSecure`) from the uniform one. -/
theorem pfSecure_node_of
    (hU : ∃ C eI c e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      Computes (prfP secBits kappa n) f F' → PRF.WellFormed (prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, IsCascade (prfP secBits kappa n) ell secBits' F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ eI ∧
        (PRF.Secure (prfP secBits kappa n) f →
          2 ^ ((e + 2) * secBits') * (16 * (ell + 1) ^ 2 * c *
            ((secBits + secBits' + kappa + n + 3 * ell + 2) * PRF.cost f) ^ e) ≤ 2 ^ secBits →
          PrefixFreePRF.PrefixFreeSecure (cascadeParams (prfP secBits kappa n) ell secBits')
            impl))
    (kappa n ell : ℕ) :
    ∃ C F a e : ℕ, ∀ (secBits secBits' : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsCascade (NMAC.prfP secBits kappa n) ell secBits' F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + 1) * PRF.cost f) ^ e ∧
        (PRF.Secure (NMAC.prfP secBits kappa n) f →
          2 ^ (a * secBits') * (F * ((secBits + 1) * PRF.cost f) ^ e) ≤ 2 ^ secBits →
          PrefixFreePRF.PrefixFreeSecure
            (NMAC.cascadeParams (NMAC.prfP secBits kappa n) ell secBits') impl) := by
  obtain ⟨C, eI, c, e, hU⟩ := hU
  refine ⟨C * (kappa + n + ell + 1) ^ eI, 16 * (ell + 1) ^ 2 * c * (kappa + n + 3 * ell + 2) ^ e,
    2 * e + 2, eI + e, fun secBits secBits' f F' hc hw => ?_⟩
  obtain ⟨impl, h1, h2, h3⟩ := hU kappa n ell secBits secBits' f F' hc hw
  have hcf := one_le_prfCost f
  refine ⟨impl, h1, h2.trans ?_, fun hsec hpar => h3 hsec ?_⟩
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
    have hS : secBits + secBits' + kappa + n + 3 * ell + 2 ≤
        (secBits' + 1) * (kappa + n + 3 * ell + 2) * (secBits + 1) := by
      have hK : 1 ≤ kappa + n + 3 * ell + 2 := by omega
      have hX : secBits + secBits' + 1 ≤ (secBits' + 1) * (secBits + 1) := by nlinarith
      calc secBits + secBits' + kappa + n + 3 * ell + 2
          ≤ (secBits + secBits' + 1) * (kappa + n + 3 * ell + 2) := by nlinarith
        _ ≤ (secBits' + 1) * (secBits + 1) * (kappa + n + 3 * ell + 2) :=
          Nat.mul_le_mul_right _ hX
        _ = _ := by ring
    calc 2 ^ ((e + 2) * secBits') * (16 * (ell + 1) ^ 2 * c *
          ((secBits + secBits' + kappa + n + 3 * ell + 2) * PRF.cost f) ^ e)
        ≤ 2 ^ ((e + 2) * secBits') * (16 * (ell + 1) ^ 2 * c *
          ((secBits' + 1) * (kappa + n + 3 * ell + 2) * (secBits + 1) * PRF.cost f) ^ e) := by
          gcongr
      _ = 2 ^ ((e + 2) * secBits') * (secBits' + 1) ^ e * (16 * (ell + 1) ^ 2 * c *
          (kappa + n + 3 * ell + 2) ^ e * ((secBits + 1) * PRF.cost f) ^ e) := by
          rw [show (secBits' + 1) * (kappa + n + 3 * ell + 2) * (secBits + 1) * PRF.cost f =
            (secBits' + 1) * ((kappa + n + 3 * ell + 2) * ((secBits + 1) * PRF.cost f)) by ring,
            mul_pow, mul_pow]
          ring
      _ ≤ 2 ^ ((e + 2) * secBits') * (2 ^ secBits') ^ e * (16 * (ell + 1) ^ 2 * c *
          (kappa + n + 3 * ell + 2) ^ e * ((secBits + 1) * PRF.cost f) ^ (eI + e)) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl e))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega)))
      _ = 2 ^ ((2 * e + 2) * secBits') * (16 * (ell + 1) ^ 2 * c * (kappa + n + 3 * ell + 2) ^ e *
          ((secBits + 1) * PRF.cost f) ^ (eI + e)) := by
          rw [← pow_mul, ← pow_add]
          congr 2
          ring
      _ ≤ 2 ^ secBits := hpar

end Foundations.Cascade
