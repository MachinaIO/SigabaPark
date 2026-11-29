import Definitions.Def_WE_L1Homogenize

open AdvancedEncryption.WE.L1Homogenize

/-- NO-instance lower bound for Kannan homogenization: if every nonzero lattice
vector `B z'` has `ℓ_1` norm at least `D`, every shifted vector `B z' - t` has
`ℓ_1` norm at least `D`, and `D ≤ 2 * w`, then every nonzero Kannan vector
`(z, k)` satisfies `D ≤ kannanEval B t w z k`. -/
theorem AdvancedEncryption.WE.L1Homogenize.kannan_no_homogenization
    (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) (w D : ℕ)
    (z : Fin n → ℤ) (k : ℤ)
    (hsvp : ∀ z' : Fin n → ℤ, isNonzeroVec z' → D ≤ l1Norm (B.mulVec z'))
    (hcvp : ∀ z' : Fin n → ℤ, D ≤ l1Norm (fun i => (B.mulVec z') i - t i))
    (hw : D ≤ 2 * w)
    (hnz : isNonzeroVec z ∨ k ≠ 0) :
    D ≤ kannanEval B t w z k := by
  sorry
