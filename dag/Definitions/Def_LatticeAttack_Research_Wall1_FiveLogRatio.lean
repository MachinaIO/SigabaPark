import Definitions.Def_LatticeAttack_Research_Wall1_LogRatioRecurrence

set_option autoImplicit true

/-! The five-support logarithmic combination as a difference of two product logarithms.
The input series must be normalized; no independence is inferred here. -/
noncomputable section
namespace SigabaNeo.Wall1.FiveLogRatio
open PowerSeries ExponentialCoefficientRecurrence

theorem logOf_finset_prod {ι : Type*} (S : Finset ι) (F : ι → PowerSeries ℝ)
    (hF : ∀ i ∈ S, constantCoeff (F i) = 1) :
    logOf (∏ i ∈ S, F i) = ∑ i ∈ S, logOf (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [logOf_eq]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      logOf_mul_normalized _ _ (hF a (by simp))
        (by
          rw [map_prod]
          exact Finset.prod_eq_one (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi ↦ hF i (by simp [hi]))]

def numerator (F : PowerSeries ℝ) (T : Fin 10 → PowerSeries ℝ) := F * ∏ i, T i

def denominator (Q A : Fin 5 → PowerSeries ℝ) := (∏ i, Q i) * (∏ i, A i) ^ 3

theorem correction_eq (F : PowerSeries ℝ) (T : Fin 10 → PowerSeries ℝ)
    (Q A : Fin 5 → PowerSeries ℝ) (hF : constantCoeff F = 1)
    (hT : ∀ i, constantCoeff (T i) = 1) (hQ : ∀ i, constantCoeff (Q i) = 1)
    (hA : ∀ i, constantCoeff (A i) = 1) :
    LogRatioRecurrence.correction (numerator F T) (denominator Q A) =
      logOf F - (∑ i, logOf (Q i)) + (∑ i, logOf (T i)) -
        3 * (∑ i, logOf (A i)) := by
  have ha : constantCoeff (∏ i, A i) = 1 := by simp [map_prod, hA]
  have hp : logOf ((∏ i, A i) ^ 3) = 3 * logOf (∏ i, A i) := by
    rw [pow_succ, pow_two, logOf_mul_normalized _ _ (by simp [ha]) ha,
      logOf_mul_normalized _ _ ha ha]
    ring
  unfold LogRatioRecurrence.correction numerator denominator
  rw [logOf_mul_normalized _ _ hF (by simp [map_prod, hT]),
    logOf_mul_normalized _ _ (by simp [map_prod, hQ]) (by simp [ha]), hp,
    logOf_finset_prod _ T (by simp [hT]),
    logOf_finset_prod _ Q (by simp [hQ]), logOf_finset_prod _ A (by simp [hA])]
  ring

end SigabaNeo.Wall1.FiveLogRatio
#print axioms SigabaNeo.Wall1.FiveLogRatio.correction_eq
