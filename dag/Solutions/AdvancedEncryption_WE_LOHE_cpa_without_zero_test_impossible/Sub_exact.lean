import Definitions.Def_WE_LOHE

open AdvancedEncryption.WE.LOHE

theorem solution
    {CT : Type} [Fintype CT]
    (p0 p1 dec : CT → ℚ)
    (ε : ℚ)
    (hdec : ∀ ct : CT, 0 ≤ dec ct ∧ dec ct ≤ 1)
    (hcpa : ∑ ct : CT, |p0 ct - p1 ct| ≤ ε) :
    |(∑ ct : CT, dec ct * p0 ct) - (∑ ct : CT, dec ct * p1 ct)| ≤ ε := by
  have hsub : (∑ ct : CT, dec ct * p0 ct) - (∑ ct : CT, dec ct * p1 ct) =
      ∑ ct : CT, dec ct * (p0 ct - p1 ct) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun ct _ => ?_)
    ring
  rw [hsub]
  calc
    |∑ ct : CT, dec ct * (p0 ct - p1 ct)|
        ≤ ∑ ct : CT, |dec ct * (p0 ct - p1 ct)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ct : CT, dec ct * |p0 ct - p1 ct| := by
          refine Finset.sum_congr rfl (fun ct _ => ?_)
          rw [abs_mul, abs_of_nonneg (hdec ct).1]
    _ ≤ ∑ ct : CT, 1 * |p0 ct - p1 ct| := by
          refine Finset.sum_le_sum (fun ct _ => ?_)
          exact mul_le_mul_of_nonneg_right (hdec ct).2 (abs_nonneg _)
    _ = ∑ ct : CT, |p0 ct - p1 ct| := by
          refine Finset.sum_congr rfl (fun ct _ => one_mul _)
    _ ≤ ε := hcpa
