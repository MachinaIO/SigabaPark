import Definitions.Def_LatticeAttack_Research_Wall1_SlackCoefficientCover

set_option autoImplicit true

/-! Structural dual constraints forced by distinct normalized coefficient rows. -/
noncomputable section
namespace SigabaNeo.Wall1.NormalizedCoefficientDual
open Finset
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Normalization forces every two-row relation to have opposite coefficients. -/
theorem pair_relation_sum_zero {K : Type*} [Field K] {r : ℕ}
    (x y : Fin r → K) (hx : ∑ j, x j = 1) (hy : ∑ j, y j = 1)
    (s t : K) (hrel : ∀ j, s*x j + t*y j = 0) : s+t=0 := by
  have h := congrArg (fun f : Fin r → K ↦ ∑ j, f j) (funext hrel)
  simpa only [sum_add_distrib, ← mul_sum, hx, hy, mul_one, sum_const_zero] using h

/-- Distinct normalized rows are linearly independent in pairs. Thus no nonzero
relation supported on one or two coordinate positions belongs to the dual code. -/
theorem pair_relation_trivial {K : Type*} [Field K] {r : ℕ}
    (x y : Fin r → K) (hx : ∑ j, x j = 1) (hy : ∑ j, y j = 1)
    (hne : x ≠ y) (s t : K) (hrel : ∀ j, s*x j + t*y j = 0) : s=0 ∧ t=0 := by
  have hs := pair_relation_sum_zero x y hx hy s t hrel
  have ht : t = -s := eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hs)
  have hz : s=0 := by
    by_contra hn
    apply hne
    funext j
    apply mul_left_cancel₀ hn
    have h := hrel j
    rw [ht, neg_mul] at h
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
  exact ⟨hz, by simpa only [hz, neg_zero] using ht⟩

/-- Every admissible coefficient encoding excludes all two-position dual relations. -/
theorem admissible_pair_relation_trivial {h r : ℕ}
    (p : SlackMomentCertificate.CoefficientEncoding h r)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings h r)
    (i j : Fin h) (hij : i ≠ j) (s t : ZMod 3329)
    (hrel : ∀ k, s*p.2 i k + t*p.2 j k = 0) : s=0 ∧ t=0 := by
  have h := (mem_filter.mp hp).2
  exact pair_relation_trivial (p.2 i) (p.2 j) (h.2.1 i) (h.2.1 j)
    (fun he ↦ hij (h.1 he)) s t hrel

/-- Every relation in the dual code has coordinate sum zero. -/
theorem dual_relation_sum_zero {K : Type*} [Field K] {h r : ℕ}
    (c : Fin h → Fin r → K) (hc : ∀ i, ∑ j, c i j = 1)
    (w : Fin h → K) (hw : ∀ j, ∑ i, w i * c i j = 0) : ∑ i, w i = 0 := by
  calc
    _ = ∑ i, ∑ j, w i * c i j := by simp only [← mul_sum, hc, mul_one]
    _ = ∑ j, ∑ i, w i * c i j := sum_comm
    _ = 0 := by simp only [hw, sum_const_zero]

end SigabaNeo.Wall1.NormalizedCoefficientDual
#print axioms SigabaNeo.Wall1.NormalizedCoefficientDual.admissible_pair_relation_trivial
#print axioms SigabaNeo.Wall1.NormalizedCoefficientDual.dual_relation_sum_zero
