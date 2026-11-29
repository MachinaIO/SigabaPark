import Definitions.Def_LatticeAttack_Research_Wall1_FiveBaselineCancellation
import Definitions.Def_LatticeAttack_Research_Wall1_SupportCoefficientCancellation

set_option autoImplicit true

/-! Support extraction of the finite log expansion, with missing-label factors retained. -/
noncomputable section
namespace SigabaNeo.Wall1.FiveSeriesDefectExpansion
open Finset PowerSeries FiveSupportLogPolynomial MissingLabelCancellation ExactSupportReconstruction
open scoped Classical

def cancelledTupleSeries (p : Fin 5 → ℝ) (W : Finset (Fin 5))
    {r : ℕ} (a : Fin r → Finset (Fin 5)) : PowerSeries ℝ :=
  X^(tupleDegree a) *
    ((∏ i ∈ tupleSupport a, ((1 + C (p i) * X)⁻¹)^r) *
      ∏ i ∈ W \ tupleSupport a, (((1 + C (p i) * X)⁻¹)^r - 1))

theorem exactSupport_tuple (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (W : Finset (Fin 5)) {r : ℕ} (a : Fin r → Finset (Fin 5))
    (ha : tupleSupport a ⊆ W) (n : ℕ) :
    exactSupport (fun S ↦ if tupleSupport a ⊆ S then tupleWeight p m a *
      coeff n (X^(tupleDegree a) * ((baseline p S)⁻¹)^r) else 0) W =
      tupleWeight p m a * coeff n (cancelledTupleSeries p W a) := by
  have hf : (fun S ↦ if tupleSupport a ⊆ S then tupleWeight p m a *
      coeff n (X^(tupleDegree a) * ((baseline p S)⁻¹)^r) else 0) =
      (fun S ↦ tupleWeight p m a * (if tupleSupport a ⊆ S then
        coeff n (X^(tupleDegree a) * ((baseline p S)⁻¹)^r) else 0)) := by
    funext S
    split_ifs <;> simp
  rw [hf, exactSupport_const_mul]
  congr 1
  simp_rw [baseline_inverse_power]
  have h := exactSupport_forced_coeff_product (tupleSupport a) (W \ tupleSupport a)
    (disjoint_left.mpr (fun i hi hs ↦ (mem_sdiff.mp hs).2 hi)) (fun i ↦ ((1 + C (p i) * X)⁻¹)^r) (X^(tupleDegree a)) n
  simpa only [union_sdiff_of_subset ha, cancelledTupleSeries] using h

/-- The exact support of the log difference is a finite sum of cancelled tuple coefficients. -/
theorem exactSupport_log_defect_tuple_sum (p : Fin 5 → ℝ)
    (m : Finset (Fin 5) → ℝ) (F : Finset (Fin 5) → PowerSeries ℝ)
    (W : Finset (Fin 5)) (hF : ∀ S n, coeff n (F S) = supportCoeff p m S n)
    (n : ℕ) (hn : n ≤ 24) :
    exactSupport (fun S ↦ coeff n (logOf (F S) - logOf (baseline p S))) W =
      ∑ r ∈ range 9, coeff r (PowerSeries.log ℝ) *
        ∑ a ∈ defectTuples W r, tupleWeight p m a * coeff n (cancelledTupleSeries p W a) := by
  trans exactSupport (fun S ↦ ∑ r ∈ range 9, coeff r (PowerSeries.log ℝ) *
    ∑ a ∈ defectTuples W r, if tupleSupport a ⊆ S then
      tupleWeight p m a * coeff n (X^(tupleDegree a) * ((baseline p S)⁻¹)^r) else 0) W
  · apply exactSupport_congr
    intro S hS
    exact coeff_log_defect_ambient_tuple_sum p m (F S) W S (mem_powerset.mp hS)
      (hF S) n hn
  · rw [exactSupport_finset_sum]
    apply sum_congr rfl
    intro r _
    rw [exactSupport_const_mul, exactSupport_finset_sum]
    congr 1
    apply sum_congr rfl
    intro a ha
    exact exactSupport_tuple p m W a (mem_defectTuples_iff.mp ha).2 n

end SigabaNeo.Wall1.FiveSeriesDefectExpansion
#print axioms SigabaNeo.Wall1.FiveSeriesDefectExpansion.exactSupport_log_defect_tuple_sum
