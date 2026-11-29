import Definitions.Def_Open_SDBarrier

open OpenProblems.SDBarrier

theorem OpenProblems.SDBarrier.tv_separates_yes_no
    {Inst Ω : Type*} [Fintype Ω]
    (L : Inst → Prop) (D : Inst → Ω → ℝ) (U : Ω → ℝ) (ε : ℝ)
    (hred : isSDReduction L D U ε) (x y : Inst) (hx : L x) (hy : ¬ L y) :
    1 - 2 * ε ≤ tvDist (D x) (D y) := by sorry
