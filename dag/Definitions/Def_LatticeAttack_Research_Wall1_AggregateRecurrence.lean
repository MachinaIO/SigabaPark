import Definitions.Def_LatticeAttack_Research_Wall1_AggregateCoefficientMajorant

set_option autoImplicit true

/-! Aggregate coefficient recurrences for normalized varying denominators. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientMajorant
open Finset PowerSeries

def mass {α : Type*} (S : Finset α) (F : α → PowerSeries ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ S, |coeff n (F s)|

theorem normalized_product_recurrence (F G J : PowerSeries ℝ)
    (hG : constantCoeff G = 1) (h : F*G = J) (n : ℕ) :
    coeff n F = coeff n J - ∑ i ∈ range n, coeff i F * coeff (n-i) G := by
  have he := congrArg (coeff n) h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at he
  simp only [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hG, mul_one] at he
  linarith

theorem mass_recurrence {α : Type*} (S : Finset α) (F G J : α → PowerSeries ℝ)
    (H K : PowerSeries ℝ) (hG0 : ∀ s ∈ S, constantCoeff (G s) = 1)
    (hid : ∀ s ∈ S, F s * G s = J s)
    (hJ : AggregateMajorized S J H) (hG : ∀ s ∈ S, AbsMajorized (G s) K) (n : ℕ) :
    mass S F n ≤ coeff n H + ∑ i ∈ range n, mass S F i * coeff (n-i) K := by
  have hp (s) (hs : s ∈ S) : |coeff n (F s)| ≤ |coeff n (J s)| +
      ∑ i ∈ range n, |coeff i (F s)| * coeff (n-i) K := by
    rw [normalized_product_recurrence _ _ _ (hG0 s hs) (hid s hs) n]
    apply (abs_sub _ _).trans
    apply add_le_add le_rfl
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hG s hs (n-i)) (abs_nonneg _)
  calc
    _ ≤ ∑ s ∈ S, (|coeff n (J s)| +
        ∑ i ∈ range n, |coeff i (F s)| * coeff (n-i) K) := sum_le_sum hp
    _ = mass S J n + ∑ i ∈ range n, mass S F i * coeff (n-i) K := by
      rw [sum_add_distrib, sum_comm]
      simp only [mass, sum_mul]
    _ ≤ _ := add_le_add (hJ n) le_rfl

def convolutionEnvelope (h k : ℕ → ℝ) (n : ℕ) : ℝ :=
  h n + ∑ i : Fin n, convolutionEnvelope h k i.val * k (n-i.val)
termination_by n

theorem convolutionEnvelope_eq (h k : ℕ → ℝ) (n : ℕ) :
    convolutionEnvelope h k n = h n +
      ∑ i ∈ range n, convolutionEnvelope h k i * k (n-i) := by
  rw [convolutionEnvelope]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ convolutionEnvelope h k i * k (n-i)) n

theorem mass_le_envelope {α : Type*} (S : Finset α) (F G J : α → PowerSeries ℝ)
    (H K : PowerSeries ℝ) (hG0 : ∀ s ∈ S, constantCoeff (G s) = 1)
    (hid : ∀ s ∈ S, F s * G s = J s)
    (hJ : AggregateMajorized S J H) (hG : ∀ s ∈ S, AbsMajorized (G s) K)
    (hK : ∀ n, 0 ≤ coeff n K) (n : ℕ) :
    mass S F n ≤ convolutionEnvelope (fun i ↦ coeff i H) (fun i ↦ coeff i K) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [convolutionEnvelope_eq]
    apply (mass_recurrence S F G J H K hG0 hid hJ hG n).trans
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (ih i (mem_range.mp hi)) (hK _)

end SigabaNeo.Wall1.CoefficientMajorant
#print axioms SigabaNeo.Wall1.CoefficientMajorant.mass_le_envelope
