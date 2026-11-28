import Definitions.Def_LatticeAttack_Research_Wall1_FiniteFourierRelation
import Definitions.Def_LatticeAttack_Research_Wall1_FourierGeneralMajorant

set_option autoImplicit true

/-! Arbitrary-arity Fourier representation and even-order relation comparison. -/
noncomputable section
namespace SigabaNeo.Wall1.FiniteFourierRelation
open Finset AddChar
open scoped Classical
variable {q h : ℕ} [NeZero q]

/-- The relation retains all variables, with arbitrary coefficients and right-hand side. -/
def higherRelation (f : ZMod q → ℂ) (a : Fin h → ZMod q) (s : ZMod q) : ℂ :=
  ∑ x : Fin h → ZMod q, if (∑ i, a i*x i) = s then ∏ i, f (x i) else 0

lemma character_sum {ι : Type*} (S : Finset ι) (v : ι → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ S, v i) = ∏ i ∈ S, ZMod.stdAddChar (v i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, map_add_eq_mul, ih]

/-- Exact Fourier formula in every arity, with explicit factor q. -/
theorem higher_transform_product_sum (f : ZMod q → ℂ) (a : Fin h → ZMod q)
    (s : ZMod q) :
    (∑ t, ZMod.stdAddChar (-(t*s)) * ∏ i, transform f (a i*t)) =
      (q : ℂ) * higherRelation f a s := by
  have expand (t : ZMod q) :
      ZMod.stdAddChar (-(t*s)) * (∏ i, transform f (a i*t)) =
      ∑ x : Fin h → ZMod q,
        ZMod.stdAddChar (t*((∑ i, a i*x i)-s)) * ∏ i, f (x i) := by
    simp only [transform, Fintype.prod_sum, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [prod_mul_distrib]
    have he : t*((∑ i, a i*x i)-s) = -(t*s) + ∑ i, a i*t*x i := by
      rw [mul_sub, mul_sum]
      simp only [mul_comm, mul_left_comm]
      ring
    rw [he, map_add_eq_mul, character_sum]
    ring
  simp_rw [expand]
  rw [sum_comm]
  simp only [higherRelation, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul, orthogonality]
  simp only [sub_eq_zero]
  split_ifs <;> simp

/-- Uniform power-sum bound for every nonzero coefficient vector. -/
theorem norm_higher_relation_le [Fact (Nat.Prime q)] (hh : 0 < h)
    (f : ZMod q → ℂ) (a : Fin h → ZMod q) (ha : ∀ i, a i ≠ 0) (s : ZMod q) :
    ‖higherRelation f a s‖ ≤ (∑ t, ‖transform f t‖^h)/(q : ℝ) := by
  have hp (t : ZMod q) : ‖ZMod.stdAddChar (-(t*s))‖ ≤ 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have H := FourierGeneralMajorant.norm_sum_multiplicative_product_le hh (transform f)
    (fun t ↦ ZMod.stdAddChar (-(t*s))) hp a ha
  rw [higher_transform_product_sum, norm_mul] at H
  apply (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))).mpr
  simpa [mul_comm] using H

lemma even_power_of_real_even (he : Even h) (f : ZMod q → ℝ)
    (hf : ∀ x, f (-x) = f x) (t : ZMod q) :
    (‖transform (fun x ↦ (f x : ℂ)) t‖^h : ℂ) =
      (transform (fun x ↦ (f x : ℂ)) t)^h := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (transform_real_even f hf t)
  rw [hr, Complex.norm_real, Real.norm_eq_abs]
  norm_cast
  exact he.pow_abs r

/-- Every positive even arity has the equal-coefficient comparison, including shifted relations. -/
theorem norm_higher_relation_le_equal [Fact (Nat.Prime q)] (hh : 0 < h) (he : Even h)
    (f : ZMod q → ℝ) (hf : ∀ x, f (-x) = f x)
    (a : Fin h → ZMod q) (ha : ∀ i, a i ≠ 0) (s : ZMod q) :
    ‖higherRelation (fun x ↦ (f x : ℂ)) a s‖ ≤
      ‖higherRelation (fun x ↦ (f x : ℂ)) (fun _ : Fin h ↦ 1) 0‖ := by
  let F := transform (fun x ↦ (f x : ℂ))
  have hs : ((∑ t, ‖F t‖^h : ℝ) : ℂ) =
      (q : ℂ) * higherRelation (fun x ↦ (f x : ℂ)) (fun _ : Fin h ↦ 1) 0 := by
    dsimp only [F]
    push_cast
    simp_rw [even_power_of_real_even he f hf]
    simpa only [mul_zero, neg_zero, map_zero_eq_one, one_mul, prod_const,
      card_univ, Fintype.card_fin] using
      higher_transform_product_sum (fun x ↦ (f x : ℂ)) (fun _ : Fin h ↦ 1) 0
  have hn := congrArg norm hs
  have hn0 : 0 ≤ ∑ t, ‖F t‖^h := sum_nonneg (fun _ _ ↦ by positivity)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn0, norm_mul,
    Complex.norm_natCast] at hn
  have H := norm_higher_relation_le hh (fun x ↦ (f x : ℂ)) a ha s
  change ‖higherRelation (fun x ↦ (f x : ℂ)) a s‖ ≤ (∑ t, ‖F t‖^h)/(q : ℝ) at H
  rw [hn, mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne q)] at H
  exact H

/-- Real weighted relation, with the same tuple convention as its complex counterpart. -/
def realHigherRelation (f : ZMod q → ℝ) (a : Fin h → ZMod q) (s : ZMod q) : ℝ :=
  ∑ x : Fin h → ZMod q, if (∑ i, a i*x i) = s then ∏ i, f (x i) else 0

lemma higherRelation_ofReal (f : ZMod q → ℝ) (a : Fin h → ZMod q) (s : ZMod q) :
    higherRelation (fun x ↦ (f x : ℂ)) a s = (realHigherRelation f a s : ℂ) := by
  simp only [higherRelation, realHigherRelation, Complex.ofReal_sum, Complex.ofReal_prod,
    apply_ite, Complex.ofReal_zero]

lemma realHigherRelation_nonneg (f : ZMod q → ℝ) (hf : ∀ x, 0 ≤ f x)
    (a : Fin h → ZMod q) (s : ZMod q) : 0 ≤ realHigherRelation f a s := by
  apply sum_nonneg
  intro x _
  split_ifs
  · exact prod_nonneg (fun i _ ↦ hf _)
  · exact le_rfl

/-- The even-order comparison applies directly to nonnegative Gaussian residue weights. -/
theorem realHigherRelation_le_equal [Fact (Nat.Prime q)] (hh : 0 < h) (he : Even h)
    (f : ZMod q → ℝ) (hf : ∀ x, f (-x) = f x) (hpos : ∀ x, 0 ≤ f x)
    (a : Fin h → ZMod q) (ha : ∀ i, a i ≠ 0) (s : ZMod q) :
    realHigherRelation f a s ≤ realHigherRelation f (fun _ : Fin h ↦ 1) 0 := by
  have H := norm_higher_relation_le_equal hh he f hf a ha s
  simpa only [higherRelation_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (realHigherRelation_nonneg f hpos a s),
    abs_of_nonneg (realHigherRelation_nonneg f hpos (fun _ ↦ 1) 0)] using H

end SigabaNeo.Wall1.FiniteFourierRelation
#print axioms SigabaNeo.Wall1.FiniteFourierRelation.higher_transform_product_sum
#print axioms SigabaNeo.Wall1.FiniteFourierRelation.norm_higher_relation_le_equal

#print axioms SigabaNeo.Wall1.FiniteFourierRelation.realHigherRelation_le_equal
