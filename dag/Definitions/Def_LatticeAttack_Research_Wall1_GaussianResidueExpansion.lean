import Definitions.Def_LatticeAttack_Research_Wall1_PeriodizedGaussianRelation

set_option autoImplicit true

/-! Exact weighted residue summation for the periodized integer Gaussian. -/
noncomputable section
namespace SigabaNeo.Wall1.GaussianResidueExpansion
open Finset PeriodizedGaussianRelation
variable {q : ℕ} [NeZero q]

lemma weighted_summable {β : ℝ} (hβ : 0 < β) (H : ZMod q → ℝ) :
    Summable (fun z : ℤ ↦ Real.exp (-β*(z:ℝ)^2) * H (z : ZMod q)) := by
  let C := ∑ r, |H r|
  apply Summable.of_norm_bounded ((summable_int_gauss hβ).mul_right C)
  intro z
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact single_le_sum (fun r _ ↦ abs_nonneg (H r)) (mem_univ _)

/-- Finite summation over residues equals summation over all integer lifts,
including an arbitrary signed real test function. -/
theorem weighted_sum_eq {β : ℝ} (hβ : 0 < β) (H : ZMod q → ℝ) :
    (∑ r, weight β r * H r) =
      ∑' z : ℤ, Real.exp (-β*(z:ℝ)^2) * H (z : ZMod q) := by
  have h := (weighted_summable hβ H).hasSum.tsum_fiberwise
    (fun z : ℤ ↦ (z : ZMod q))
  rw [← h.tsum_eq, tsum_fintype]
  apply sum_congr rfl
  intro r _
  change weight β r * H r =
    ∑' z : {z : ℤ // (z : ZMod q) = r}, Real.exp (-β*(z.val:ℝ)^2)*H (z.val : ZMod q)
  unfold weight
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  rw [z.property]

/-- Four weighted residue variables expand into four integer variables. -/
theorem four_weighted_sum_eq {β : ℝ} (hβ : 0 < β)
    (H : ZMod q → ZMod q → ZMod q → ZMod q → ℝ) :
    (∑ r, weight β r * (∑ s, weight β s * (∑ t, weight β t *
      (∑ u, weight β u * H r s t u)))) =
    ∑' x : ℤ, Real.exp (-β*(x:ℝ)^2) *
      (∑' y : ℤ, Real.exp (-β*(y:ℝ)^2) *
        (∑' z : ℤ, Real.exp (-β*(z:ℝ)^2) *
          (∑' w : ℤ, Real.exp (-β*(w:ℝ)^2) * H x y z w))) := by
  simp_rw [weighted_sum_eq hβ]

/-- The actual finite-field four-term relation expands to an iterated integer Gaussian sum. -/
theorem relation_expansion {β : ℝ} (hβ : 0 < β) (a b c d : ZMod q) :
    FiniteFourierRelation.realRelation (weight β) a b c d =
      ∑' x : ℤ, ∑' y : ℤ, ∑' z : ℤ, ∑' w : ℤ,
        if a*(x : ZMod q)+b*(y : ZMod q)+c*(z : ZMod q)+d*(w : ZMod q) = 0 then
          Real.exp (-β*((x:ℝ)^2+(y:ℝ)^2+(z:ℝ)^2+(w:ℝ)^2)) else 0 := by
  have h := four_weighted_sum_eq hβ
    (fun r s t u ↦ if a*r+b*s+c*t+d*u = 0 then (1:ℝ) else 0)
  have hl : (∑ r, weight β r * (∑ s, weight β s * (∑ t, weight β t *
      (∑ u, weight β u * (if a*r+b*s+c*t+d*u = 0 then (1:ℝ) else 0))))) =
      FiniteFourierRelation.realRelation (weight β) a b c d := by
    simp only [FiniteFourierRelation.realRelation, mul_sum, mul_ite, mul_one, mul_zero,
      mul_assoc]
  rw [hl] at h
  rw [h]
  simp_rw [← tsum_mul_left]
  apply tsum_congr; intro x
  apply tsum_congr; intro y
  apply tsum_congr; intro z
  apply tsum_congr; intro w
  split_ifs
  · simp only [mul_one, ← Real.exp_add]
    congr 1
    ring
  · simp

end SigabaNeo.Wall1.GaussianResidueExpansion
#print axioms SigabaNeo.Wall1.GaussianResidueExpansion.weighted_sum_eq
#print axioms SigabaNeo.Wall1.GaussianResidueExpansion.four_weighted_sum_eq

#print axioms SigabaNeo.Wall1.GaussianResidueExpansion.relation_expansion
