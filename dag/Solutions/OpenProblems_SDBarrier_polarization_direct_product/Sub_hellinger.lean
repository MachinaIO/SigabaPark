import Definitions.Def_Open_SDBarrier
import CslibFrontier.Probability.Hellinger

open OpenProblems.SDBarrier Cslib.Probability.PMF
open scoped Cslib.Probability.PMF

theorem solution
    {Ω : Type*} [Fintype Ω]
    (p q : Ω → ℝ) (hp : isProbDist p) (hq : isProbDist q) (k : ℕ) :
    1 - (Real.sqrt (1 - (tvDist p q) ^ 2)) ^ k ≤ tvDist (prodDist k p) (prodDist k q) := by
  classical
  let pmf (r : Ω → ℝ) (hr : isProbDist r) : PMF Ω :=
    PMF.ofFintype (fun x => ENNReal.ofReal (r x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hr.1 x), hr.2, ENNReal.ofReal_one])
  have mass (r : Ω → ℝ) (hr : isProbDist r) (x : Ω) :
      ((pmf r hr) x).toReal = r x := ENNReal.toReal_ofReal (hr.1 x)
  have hdist : dist (pmf p hp) (pmf q hq) = tvDist p q := by
    simp only [dist_eq, mass, tvDist, l1Dist]
    ring
  have hprod : dist (iid (pmf p hp) k) (iid (pmf q hq) k) =
      tvDist (prodDist k p) (prodDist k q) := by
    simp only [dist_eq, iid_apply, ENNReal.toReal_prod, mass, tvDist, l1Dist, prodDist]
    ring
  have hupper := dist_sq_le_hellingerSq_mul_two_sub (pmf p hp) (pmf q hq)
  rw [hdist, hellingerSq_eq_one_sub_bhattacharyya] at hupper
  have hbc : bhattacharyya (pmf p hp) (pmf q hq) ≤ Real.sqrt (1 - (tvDist p q) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hlower := hellingerSq_le_dist (iid (pmf p hp) k) (iid (pmf q hq) k)
  rw [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_iid, hprod] at hlower
  exact (sub_le_sub_left (pow_le_pow_left₀ (bhattacharyya_nonneg _ _) hbc k) 1).trans hlower
