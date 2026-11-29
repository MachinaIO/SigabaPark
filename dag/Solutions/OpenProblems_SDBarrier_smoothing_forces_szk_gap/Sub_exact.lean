import Definitions.Def_Open_SDBarrier

open OpenProblems.SDBarrier

theorem solution
    (N : ℕ) (τY τN σ : ℝ)
    (h : isSmoothingRegime N τY τN σ) :
    Real.sqrt (N : ℝ) < τN / τY := by
  rcases h with ⟨hτY, hτN, _hσ, hprod, hsmooth⟩
  have h1 : Real.sqrt (N : ℝ) ≤ σ * τN := (div_le_iff₀ hτN).mp hsmooth
  have h2 : σ * τN < τN / τY := by
    rw [lt_div_iff₀ hτY]
    nlinarith
  exact lt_of_le_of_lt h1 h2
