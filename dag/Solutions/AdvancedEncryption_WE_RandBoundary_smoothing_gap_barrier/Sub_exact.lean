import Definitions.Def_WE_RandBoundary

open AdvancedEncryption.WE.RandBoundary

theorem solution
    (N : ℕ) (τY τN σ : ℝ)
    (h : smoothingFeasible N τY τN σ) :
    Real.sqrt (N : ℝ) < τN / τY := by
  rcases h with ⟨hτY, hτN, _hσ, hprod, hsmooth⟩
  have h1 : Real.sqrt (N : ℝ) ≤ σ * τN := (div_le_iff₀ hτN).mp hsmooth
  have h2 : σ * τN < τN / τY := by
    rw [lt_div_iff₀ hτY]
    calc
      σ * τN * τY = (τY * σ) * τN := by ring
      _ < 1 * τN := mul_lt_mul_of_pos_right hprod hτN
      _ = τN := one_mul τN
  exact lt_of_le_of_lt h1 h2
