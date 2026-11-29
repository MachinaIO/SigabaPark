import Mathlib

namespace AdvancedEncryption.WE.QuantumCoset

/-- Concrete parameter bundle for quantum coset-state witness encryption over `F_2^n`
with subspace dimension `dimA`. -/
structure Params where
  n : ℕ
  dimA : ℕ
  deriving DecidableEq, Repr

/-- Exact finite-dimensional quantum amplitude vector over `F_2^n` with rational amplitudes. -/
abbrev StateVec (n : ℕ) := (Fin n → ZMod 2) → ℚ

/-- Exact inner product `∑ x, ψ x * φ x` between two rational state vectors over `F_2^n`. -/
def innerProd {n : ℕ} (ψ φ : StateVec n) : ℚ :=
  ∑ x : Fin n → ZMod 2, ψ x * φ x

/-- Membership predicate `x ∈ A + s` (equivalently `x - s ∈ A`) for a subspace `A ≤ F_2^n`. -/
def inCoset {n : ℕ} (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    (s x : Fin n → ZMod 2) : Prop :=
  x - s ∈ A

/-- Unnormalized coset-state indicator vector `1_{A + s}` over `F_2^n`. -/
def cosetIndicator {n : ℕ} (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] (s : Fin n → ZMod 2) : StateVec n :=
  fun x => if x - s ∈ A then 1 else 0

/-- Exact `L_1` distance `∑ x, |ρ0 x - ρ1 x|` between two finite rational density profiles. -/
def l1DensityDist {D : Type*} [Fintype D] (ρ0 ρ1 : D → ℚ) : ℚ :=
  ∑ x : D, |ρ0 x - ρ1 x|

/-- Exact POVM expectation `∑ x, M x * ρ x` of a measurement operator `M` on density `ρ`. -/
def povmExpect {D : Type*} [Fintype D] (M : D → ℚ) (ρ : D → ℚ) : ℚ :=
  ∑ x : D, M x * ρ x

end AdvancedEncryption.WE.QuantumCoset
