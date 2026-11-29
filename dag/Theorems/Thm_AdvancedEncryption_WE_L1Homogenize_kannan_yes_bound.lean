import Definitions.Def_WE_L1Homogenize

open AdvancedEncryption.WE.L1Homogenize

/-- YES-instance bound for Kannan homogenization: if `‖B z - t‖_1 ≤ r`, then
the Kannan-embedded vector `(z, 1)` has `ℓ_1` norm at most `r + w`. -/
theorem AdvancedEncryption.WE.L1Homogenize.kannan_yes_bound
    (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) (w r : ℕ)
    (z : Fin n → ℤ)
    (h : l1Norm (fun i => (B.mulVec z) i - t i) ≤ r) :
    kannanEval B t w z 1 ≤ r + w := by
  sorry
