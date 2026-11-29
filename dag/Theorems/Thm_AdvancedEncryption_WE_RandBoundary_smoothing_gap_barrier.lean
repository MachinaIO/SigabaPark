import Definitions.Def_WE_RandBoundary

open AdvancedEncryption.WE.RandBoundary

theorem AdvancedEncryption.WE.RandBoundary.smoothing_gap_barrier
    (N : ℕ) (τY τN σ : ℝ)
    (h : smoothingFeasible N τY τN σ) :
    Real.sqrt (N : ℝ) < τN / τY := by sorry
