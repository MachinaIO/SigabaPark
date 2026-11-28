import Definitions.Def_WE_VandermondeDLWE_Audit

theorem AdvancedEncryption.WE.VandermondeDLWE.Audit.siegel_kernel_exists
    (m N : ℕ) (M : Matrix (Fin m) (Fin N) ℤ) (S K : ℕ)
    (hM : ∀ u : Fin m, ∀ c : Fin N, |M u c| ≤ (S : ℤ))
    (hcard : (2 * N * S * K + 1) ^ m < (K + 1) ^ N) :
    ∃ v : Fin N → ℤ, v ≠ 0 ∧ (∀ c : Fin N, |v c| ≤ (K : ℤ)) ∧
      ∀ u : Fin m, ∑ c : Fin N, M u c * v c = 0 := by
  sorry
