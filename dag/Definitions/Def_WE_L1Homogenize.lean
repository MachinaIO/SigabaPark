import Mathlib

namespace AdvancedEncryption.WE.L1Homogenize

/-- Concrete parameter bundle for Kannan homogenization from `L1-GapCVP` to
`L1-GapSVP`: ambient dimension `m`, lattice rank `n`, YES-instance CVP radius
`r`, NO-instance CVP/SVP lower bound `D`, and Kannan embedding weight `w`. -/
structure Params where
  m : ℕ
  n : ℕ
  r : ℕ
  D : ℕ
  w : ℕ
  deriving DecidableEq, Repr

/-- Exact `ℓ_1` norm of an integer vector `v : Fin m → ℤ`. -/
def l1Norm {m : ℕ} (v : Fin m → ℤ) : ℕ :=
  ∑ i : Fin m, (v i).natAbs

/-- Predicate asserting that an integer vector `v : Fin m → ℤ` has at least one
nonzero coordinate. -/
def isNonzeroVec {m : ℕ} (v : Fin m → ℤ) : Prop :=
  ∃ i : Fin m, v i ≠ 0

/-- Exact `ℓ_1` norm of the Kannan-embedded matrix `[[B, -t], [0, w]]` applied to
`(z, k)`, equal to `‖B z - k t‖_1 + |k| · w`. -/
def kannanEval {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) (w : ℕ)
    (z : Fin n → ℤ) (k : ℤ) : ℕ :=
  l1Norm (fun i => (B.mulVec z) i - k * t i) + (k.natAbs * w)

end AdvancedEncryption.WE.L1Homogenize
