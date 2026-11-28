import Definitions.Def_LatticeAttack_Research_Wall1_FourierFourthMajorant
import Mathlib.Analysis.Fourier.ZMod

set_option autoImplicit true

/-! Exact finite Fourier representation of a weighted four-variable relation. -/
noncomputable section
namespace SigabaNeo.Wall1.FiniteFourierRelation
open Finset AddChar
variable {q : ℕ} [NeZero q]

def transform (f : ZMod q → ℂ) (t : ZMod q) : ℂ :=
  ∑ x, ZMod.stdAddChar (t*x) * f x

def relation (f : ZMod q → ℂ) (a b c d : ZMod q) : ℂ :=
  ∑ x, ∑ y, ∑ z, ∑ w,
    if a*x+b*y+c*z+d*w = 0 then f x*f y*f z*f w else 0

lemma orthogonality (s : ZMod q) :
    (∑ t, ZMod.stdAddChar (t*s)) = if s = 0 then (q : ℂ) else 0 := by
  by_cases hs : s = 0
  · simp [hs, map_zero_eq_one, ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]
    simpa only [mulShift_apply, mul_comm] using
      (sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hs))

/-- No inverse normalization is hidden: the Fourier sum is q times the relation. -/
theorem transform_product_sum (f : ZMod q → ℂ) (a b c d : ZMod q) :
    (∑ t, transform f (a*t)*transform f (b*t)*transform f (c*t)*transform f (d*t)) =
      (q : ℂ) * relation f a b c d := by
  have expand (t : ZMod q) :
      transform f (a*t)*transform f (b*t)*transform f (c*t)*transform f (d*t) =
      ∑ x, ∑ y, ∑ z, ∑ w,
        ZMod.stdAddChar (t*(a*x+b*y+c*z+d*w)) * (f x*f y*f z*f w) := by
    calc
      _ = ∑ x, ∑ y, ∑ z, ∑ w,
          (ZMod.stdAddChar (a*t*x)*f x)*(ZMod.stdAddChar (b*t*y)*f y)*
          (ZMod.stdAddChar (c*t*z)*f z)*(ZMod.stdAddChar (d*t*w)*f w) := by
        simp only [transform, ← mul_sum, ← sum_mul]
      _ = _ := by
        apply sum_congr rfl; intro x _
        apply sum_congr rfl; intro y _
        apply sum_congr rfl; intro z _
        apply sum_congr rfl; intro w _
        simp only [mul_add, map_add_eq_mul]
        have h (v r : ZMod q) : v*t*r = t*(v*r) := by ring
        simp only [h]
        ring
  simp_rw [expand]
  rw [sum_comm]
  simp only [relation, mul_sum]
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  rw [sum_comm]
  apply sum_congr rfl; intro z _
  rw [sum_comm]
  apply sum_congr rfl; intro w _
  rw [← sum_mul, orthogonality]
  split_ifs <;> simp

lemma conj_character (x : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [map_neg_eq_inv, ZMod.stdAddChar_apply]
  simpa only [Circle.coe_inv] using (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm

lemma conj_transform_real (f : ZMod q → ℝ) (t : ZMod q) :
    starRingEnd ℂ (transform (fun x ↦ (f x : ℂ)) t) =
      transform (fun x ↦ (f x : ℂ)) (-t) := by
  simp only [transform, map_sum, map_mul, Complex.conj_ofReal, conj_character, neg_mul]

lemma transform_real_even (f : ZMod q → ℝ) (hf : ∀ x, f (-x) = f x) (t : ZMod q) :
    starRingEnd ℂ (transform (fun x ↦ (f x : ℂ)) t) =
      transform (fun x ↦ (f x : ℂ)) t := by
  rw [conj_transform_real]
  unfold transform
  rw [← Equiv.sum_comp (Equiv.neg (ZMod q))
    (fun x ↦ ZMod.stdAddChar ((-t)*x) * (f x : ℂ))]
  simp only [Equiv.neg_apply, neg_mul_neg, hf]

/-- The normalized Fourier fourth-power bound for every nonzero coefficient tuple. -/
theorem norm_relation_le [Fact (Nat.Prime q)] (f : ZMod q → ℂ)
    (a b c d : ZMod q) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ‖relation f a b c d‖ ≤ (∑ t, ‖transform f t‖^4) / (q : ℝ) := by
  have h := FourierFourthMajorant.norm_sum_multiplicative_product_le
    (transform f) a b c d ha hb hc hd
  rw [transform_product_sum, norm_mul] at h
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  apply (le_div_iff₀ hq).mpr
  simpa [mul_comm] using h

lemma fourth_power_of_real_even (f : ZMod q → ℝ)
    (hf : ∀ x, f (-x) = f x) (t : ZMod q) :
    (‖transform (fun x ↦ (f x : ℂ)) t‖^4 : ℂ) =
      (transform (fun x ↦ (f x : ℂ)) t)^4 := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (transform_real_even f hf t)
  rw [hr, Complex.norm_real, Real.norm_eq_abs]
  norm_cast
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]

/-- All nonzero four-term relations are bounded by the equal-coefficient relation
for a real even weight. This is the finite Fourier comparison used by the Gaussian bound. -/
theorem norm_relation_le_equal [Fact (Nat.Prime q)] (f : ZMod q → ℝ)
    (hf : ∀ x, f (-x) = f x) (a b c d : ZMod q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ‖relation (fun x ↦ (f x : ℂ)) a b c d‖ ≤
      ‖relation (fun x ↦ (f x : ℂ)) 1 1 1 1‖ := by
  let F := transform (fun x ↦ (f x : ℂ))
  have hs : ((∑ t, ‖F t‖^4 : ℝ) : ℂ) =
      (q : ℂ) * relation (fun x ↦ (f x : ℂ)) 1 1 1 1 := by
    dsimp only [F]
    push_cast
    simp_rw [fourth_power_of_real_even f hf]
    simpa only [one_mul, show ∀ z : ℂ, z*z*z*z = z^4 from fun z ↦ by ring] using
      transform_product_sum (fun x ↦ (f x : ℂ)) 1 1 1 1
  have hn := congrArg norm hs
  have hn0 : 0 ≤ ∑ t, ‖F t‖^4 := sum_nonneg (fun _ _ ↦ by positivity)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn0, norm_mul,
    Complex.norm_natCast] at hn
  have h := norm_relation_le (fun x ↦ (f x : ℂ)) a b c d ha hb hc hd
  change ‖relation (fun x ↦ (f x : ℂ)) a b c d‖ ≤ (∑ t, ‖F t‖^4) / (q : ℝ) at h
  rw [hn, mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne q)] at h
  exact h

/-- Real weighted count, with the same ordered-tuple convention as `relation`. -/
def realRelation (f : ZMod q → ℝ) (a b c d : ZMod q) : ℝ :=
  ∑ x, ∑ y, ∑ z, ∑ w,
    if a*x+b*y+c*z+d*w = 0 then f x*f y*f z*f w else 0

lemma relation_ofReal (f : ZMod q → ℝ) (a b c d : ZMod q) :
    relation (fun x ↦ (f x : ℂ)) a b c d = (realRelation f a b c d : ℂ) := by
  simp only [relation, realRelation, Complex.ofReal_sum, Complex.ofReal_mul,
    apply_ite, Complex.ofReal_zero]

lemma realRelation_nonneg (f : ZMod q → ℝ) (hf : ∀ x, 0 ≤ f x)
    (a b c d : ZMod q) : 0 ≤ realRelation f a b c d := by
  unfold realRelation
  apply sum_nonneg; intro x _
  apply sum_nonneg; intro y _
  apply sum_nonneg; intro z _
  apply sum_nonneg; intro w _
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hf x) (hf y)) (hf z)) (hf w)
  · exact le_rfl

/-- Uniform coefficient comparison for any nonnegative, real, even weight on a prime field. -/
theorem realRelation_le_equal [Fact (Nat.Prime q)] (f : ZMod q → ℝ)
    (hf : ∀ x, f (-x) = f x) (hpos : ∀ x, 0 ≤ f x) (a b c d : ZMod q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    realRelation f a b c d ≤ realRelation f 1 1 1 1 := by
  have h := norm_relation_le_equal f hf a b c d ha hb hc hd
  simpa only [relation_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (realRelation_nonneg f hpos a b c d),
    abs_of_nonneg (realRelation_nonneg f hpos 1 1 1 1)] using h

end SigabaNeo.Wall1.FiniteFourierRelation
#print axioms SigabaNeo.Wall1.FiniteFourierRelation.transform_product_sum

#print axioms SigabaNeo.Wall1.FiniteFourierRelation.norm_relation_le
#print axioms SigabaNeo.Wall1.FiniteFourierRelation.transform_real_even

#print axioms SigabaNeo.Wall1.FiniteFourierRelation.norm_relation_le_equal

#print axioms SigabaNeo.Wall1.FiniteFourierRelation.realRelation_le_equal
