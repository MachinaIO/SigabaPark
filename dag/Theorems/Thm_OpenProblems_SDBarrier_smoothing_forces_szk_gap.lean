import Definitions.Def_Open_SDBarrier

open OpenProblems.SDBarrier

theorem OpenProblems.SDBarrier.smoothing_forces_szk_gap
    (N : ℕ) (τY τN σ : ℝ)
    (h : isSmoothingRegime N τY τN σ) :
    Real.sqrt (N : ℝ) < τN / τY := by sorry
