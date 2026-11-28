import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic

set_option autoImplicit true

/-! The finite fourth-power majorant used for four-circuit Fourier sums. -/
noncomputable section
namespace SigabaNeo.Wall1.FourierFourthMajorant
open Finset

lemma four_mul_le_fourth_sum (a b c d : ℝ) :
    4 * (a*b*c*d) ≤ a^4+b^4+c^4+d^4 := by
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (c^2-d^2), sq_nonneg (a*b-c*d)]

/-- Four permutations of a single real sequence have this uniform mixed-moment bound. -/
theorem sum_permuted_product_le {α : Type*} [Fintype α]
    (f : α → ℝ) (a b c d : Equiv.Perm α) :
    (∑ t, f (a t)*f (b t)*f (c t)*f (d t)) ≤ ∑ t, f t^4 := by
  have h := sum_le_sum (s := (univ : Finset α))
    (fun t _ ↦ four_mul_le_fourth_sum (f (a t)) (f (b t)) (f (c t)) (f (d t)))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [Equiv.sum_comp a (fun t ↦ f t^4), Equiv.sum_comp b (fun t ↦ f t^4),
    Equiv.sum_comp c (fun t ↦ f t^4), Equiv.sum_comp d (fun t ↦ f t^4)] at h
  linarith

/-- Applies directly to Fourier coefficients; no positivity assumption on them is needed. -/
theorem norm_sum_permuted_product_le {α : Type*} [Fintype α]
    (F : α → ℂ) (a b c d : Equiv.Perm α) :
    ‖∑ t, F (a t)*F (b t)*F (c t)*F (d t)‖ ≤ ∑ t, ‖F t‖^4 := by
  calc
    _ ≤ ∑ t, ‖F (a t)*F (b t)*F (c t)*F (d t)‖ := norm_sum_le _ _
    _ = ∑ t, ‖F (a t)‖*‖F (b t)‖*‖F (c t)‖*‖F (d t)‖ := by
      simp only [norm_mul]
    _ ≤ _ := sum_permuted_product_le (fun t ↦ ‖F t‖) a b c d

/-- Nonzero coefficients act by permutations, as required for prime-field Fourier sums. -/
theorem norm_sum_multiplicative_product_le {K : Type*} [GroupWithZero K] [Fintype K]
    (F : K → ℂ) (a b c d : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    ‖∑ t, F (a*t)*F (b*t)*F (c*t)*F (d*t)‖ ≤ ∑ t, ‖F t‖^4 := by
  exact norm_sum_permuted_product_le F
    (Equiv.mulLeft₀ a ha) (Equiv.mulLeft₀ b hb)
    (Equiv.mulLeft₀ c hc) (Equiv.mulLeft₀ d hd)

/-- Exact square completion for the equal-coefficient integer relation. -/
theorem four_square_completion (x y z s : ℝ) :
    x^2+y^2+z^2+(s-x-y-z)^2 =
      2*(z+(x+y-s)/2)^2 + (3/2:ℝ)*(y+(x-s)/3)^2 +
      (4/3:ℝ)*(x-s/4)^2 + s^2/4 := by
  ring

end SigabaNeo.Wall1.FourierFourthMajorant
#print axioms SigabaNeo.Wall1.FourierFourthMajorant.norm_sum_permuted_product_le

#print axioms SigabaNeo.Wall1.FourierFourthMajorant.norm_sum_multiplicative_product_le

#print axioms SigabaNeo.Wall1.FourierFourthMajorant.four_square_completion
