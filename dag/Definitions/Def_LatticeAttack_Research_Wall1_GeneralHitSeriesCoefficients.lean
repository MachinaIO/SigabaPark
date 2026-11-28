import Definitions.Def_LatticeAttack_Research_Wall1_TripleHitSeries
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit true

/-! Subset joint probabilities are the coefficients of finite event generating series. -/
noncomputable section
namespace SigabaNeo.Wall1.GeneralHitSeriesCoefficients
open Finset PowerSeries RankAdditiveSeries AffineGraphMoments TripleHitSeries
open scoped Classical
variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

/-- Expand a hit product into its simultaneously occurring subsets. -/
theorem hit_product_expansion (S : Finset ι) (P : ι → Prop) :
    (∏ i ∈ S, if P i then (1+X : PowerSeries ℝ) else 1) =
      ∑ A ∈ S.powerset, if ∀ i ∈ A, P i then (X : PowerSeries ℝ)^A.card else 0 := by
  have he : (∏ i ∈ S, if P i then (1+X : PowerSeries ℝ) else 1) =
      ∏ i ∈ S, (1 + if P i then (X : PowerSeries ℝ) else 0) := by
    apply prod_congr rfl
    intro i _
    split_ifs <;> simp
  rw [he, prod_one_add]
  apply sum_congr rfl
  intro A _
  by_cases hA : ∀ i ∈ A, P i
  · rw [if_pos hA]
    calc
      _ = ∏ _i ∈ A, (X : PowerSeries ℝ) := prod_congr rfl (fun i hi ↦ if_pos (hA i hi))
      _ = _ := prod_const _
  · rw [if_neg hA]
    push_neg at hA
    obtain ⟨i, hi, hP⟩ := hA
    apply prod_eq_zero hi
    exact if_neg hP

/-- Every coefficient is a sum of joint probabilities over subsets of that size. -/
theorem coeff_hit_series [Nonempty Ω] (S : Finset ι) (P : ι → Ω → Prop) (n : ℕ) :
    coeff n (seriesAverage (fun x : Ω ↦
      ∏ i ∈ S, if P i x then (1+X : PowerSeries ℝ) else 1)) =
      ∑ A ∈ S.powerset, if A.card = n then
        eventProbability (fun x ↦ ∀ i ∈ A, P i x) else 0 := by
  simp_rw [hit_product_expansion]
  rw [coeff_seriesAverage]
  simp only [map_sum]
  rw [average_finset_sum]
  apply sum_congr rfl
  intro A _
  by_cases hn : A.card = n
  · subst n
    simp only [ite_true]
    unfold eventProbability
    congr 1
    funext x
    split_ifs <;> simp
  · rw [if_neg hn]
    have he : (fun x : Ω ↦ coeff n
        (if ∀ i ∈ A, P i x then (X : PowerSeries ℝ)^A.card else 0)) = fun _ ↦ 0 := by
      funext x
      split_ifs <;> simp [coeff_X_pow, hn, Ne.symm hn]
    rw [he]
    simp [average]

end SigabaNeo.Wall1.GeneralHitSeriesCoefficients
#print axioms SigabaNeo.Wall1.GeneralHitSeriesCoefficients.coeff_hit_series
