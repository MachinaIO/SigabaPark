import Definitions.Def_LatticeAttack_Research_Wall1_FiniteLogDefectExpansion
import Definitions.Def_LatticeAttack_Research_Wall1_RawFiveEventBridge

set_option autoImplicit true

/-! The actual five-input law admits a finite cubic-defect logarithm expansion. -/
noncomputable section
namespace SigabaNeo.Wall1.FiveSeriesDefectExpansion
open Finset PowerSeries FiveSupportLogPolynomial FiniteLogDefectExpansion
open scoped Classical

def baseline (p : Fin 5 → ℝ) (S : Finset (Fin 5)) : PowerSeries ℝ :=
  ∏ i ∈ S, (1 + C (p i) * X)

theorem baseline_coeff (p : Fin 5 → ℝ) (S : Finset (Fin 5)) (n : ℕ) :
    coeff n (baseline p S) =
      ∑ A ∈ S.powerset, if A.card = n then ∏ i ∈ A, p i else 0 := by
  unfold baseline
  rw [prod_one_add, map_sum]
  apply sum_congr rfl
  intro A _
  rw [prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem baseline_constant (p : Fin 5 → ℝ) (S : Finset (Fin 5)) :
    constantCoeff (baseline p S) = 1 := by simp [baseline, map_prod]

/-- Pair-factorized moments agree with the baseline through degree two. -/
theorem cubic_defect (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (F : PowerSeries ℝ) (S : Finset (Fin 5))
    (hF : ∀ n, coeff n F = supportCoeff p m S n) :
    (X : PowerSeries ℝ)^3 ∣ F - baseline p S := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, hF, baseline_coeff, sub_eq_zero]
  unfold supportCoeff
  apply sum_congr rfl
  intro A _
  by_cases hA : A.card = n
  · simp [hA, subsetMoment, show n ≤ 2 by omega]
  · simp [hA]

/-- The defect is exactly the sum of higher joint-moment defects, with no extra baseline factors. -/
theorem defect_polynomial (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (F : PowerSeries ℝ) (S : Finset (Fin 5))
    (hF : ∀ n, coeff n F = supportCoeff p m S n) :
    F - baseline p S = ∑ A ∈ S.powerset,
      if 3 ≤ A.card then C (defect p m A) * X^A.card else 0 := by
  ext n
  rw [map_sub, hF, baseline_coeff]
  simp only [supportCoeff, ← sum_sub_distrib, map_sum]
  apply sum_congr rfl
  intro A _
  by_cases ha : 3 ≤ A.card
  · simp only [if_pos ha, coeff_C_mul, coeff_X_pow]
    by_cases he : A.card = n
    · simp [he, subsetMoment, defect, show ¬ A.card ≤ 2 by omega,
        show ¬ n ≤ 2 by omega]
    · simp [he, Ne.symm he]
  · have hsmall : A.card ≤ 2 := by omega
    simp [ha, subsetMoment, hsmall]

theorem coeff_log_defect (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (F : PowerSeries ℝ) (S : Finset (Fin 5))
    (hF : ∀ n, coeff n F = supportCoeff p m S n) (n : ℕ) (hn : n ≤ 24) :
    coeff n (logOf F - logOf (baseline p S)) =
      ∑ r ∈ range 9, coeff r (PowerSeries.log ℝ) *
        coeff n (((F - baseline p S) * (baseline p S)⁻¹)^r) := by
  have h := coeff_baseline_cubic_defect (baseline p S) (F - baseline p S)
    (baseline_constant p S) (cubic_defect p m F S hF) n hn
  simpa only [add_sub_cancel] using h

end SigabaNeo.Wall1.FiveSeriesDefectExpansion
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset PowerSeries ControlledPlane TerminalProjection TripleHitSeries FiveEventSeriesBridge
open FiveSeriesDefectExpansion
open scoped Classical

/-- The cubic condition is proved from actual centered pair independence. -/
theorem raw_five_log_defect_expansion {k : ℕ} (hk : k ≤ 512)
    (T : Finset (Candidate k)) (s : Fin 5 → Fin k → ℤ) (hs : Function.Injective s)
    (hc : ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664)
    (S : Finset (Fin 5)) (n : ℕ) (hn : n ≤ 24) :
    let p := fun i ↦ eventProbability (fun x : Sample × Column ↦ inputHit hk T x.1 x.2 (s i))
    let F := inputHitSeries hk T (S.image s)
    coeff n (logOf F - logOf (baseline p S)) =
      ∑ r ∈ range 9, coeff r (PowerSeries.log ℝ) *
        coeff n (((F - baseline p S) * (baseline p S)⁻¹)^r) := by
  dsimp only
  apply coeff_log_defect _
    (jointMoment (fun i (x : Sample × Column) ↦ inputHit hk T x.1 x.2 (s i)))
  · exact fun j ↦ inputHitSeries_five_coeff hk T s hs hc S j
  · exact hn

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.raw_five_log_defect_expansion
