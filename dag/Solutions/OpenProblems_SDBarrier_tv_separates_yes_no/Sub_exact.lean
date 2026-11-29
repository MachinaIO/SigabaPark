import Definitions.Def_Open_SDBarrier

open OpenProblems.SDBarrier

theorem solution
    {Inst Ω : Type*} [Fintype Ω]
    (L : Inst → Prop) (D : Inst → Ω → ℝ) (U : Ω → ℝ) (ε : ℝ)
    (hred : isSDReduction L D U ε) (x y : Inst) (hx : L x) (hy : ¬ L y) :
    1 - 2 * ε ≤ tvDist (D x) (D y) := by
  have hyes : 1 - ε ≤ tvDist (D x) U := hred.1 x hx
  have hno : tvDist (D y) U ≤ ε := hred.2 y hy
  have htri : l1Dist (D x) U ≤ l1Dist (D x) (D y) + l1Dist (D y) U := by
    unfold l1Dist
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun ω _ => abs_sub_le (D x ω) (D y ω) (U ω))
  have htv : tvDist (D x) U ≤ tvDist (D x) (D y) + tvDist (D y) U := by
    unfold tvDist
    linarith
  linarith
