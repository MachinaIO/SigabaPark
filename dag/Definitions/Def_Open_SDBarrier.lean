import Mathlib

/-!
# Statistical Distance (SD) Reduction Barrier & SZK Polarization Primitives

This module defines the finite-probability and smoothing-parameter primitives for
analyzing the Statistical Distance (`SD`) / Statistical Zero-Knowledge (`SZK`)
reduction barrier and Sahai-Vadhan polarization:

* `Params` collects finite sample-space cardinality, lattice dimension, and distance slack.
* `l1Dist p q` is the `ℓ₁` distance `∑ x, |p x - q x|` on a finite sample space `Ω`.
* `tvDist p q` is the total variation (statistical) distance `(1 / 2) * l1Dist p q`.
* `isProbDist p` asserts that `p : Ω → ℝ` is a finite probability mass function.
* `prodDist k p` is the `k`-fold independent direct product distribution `p^⊗k` on `Fin k → Ω`.
* `isSDReduction L D U ε` captures a statistical-distance reduction from `L` to distinguishing
  `D x` from a reference distribution `U` with error parameter `ε`.
* `isSmoothingRegime N τY τN σ` captures simultaneous YES-instance decoding (`τY * σ < 1`)
  and NO-instance smoothing (`√N / τN ≤ σ`).
-/

namespace OpenProblems.SDBarrier

/-- Parameters for the SD/SZK barrier and polarization formalization. -/
structure Params where
  omegaCard : ℕ
  N : ℕ
  eps : ℚ

/-- `ℓ₁` distance between two real-valued functions on a finite sample space `Ω`. -/
noncomputable def l1Dist {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  ∑ x : Ω, |p x - q x|

/-- Total variation (statistical) distance between two functions on a finite sample space `Ω`. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * l1Dist p q

/-- Predicate asserting that `p : Ω → ℝ` is a probability distribution on a finite space `Ω`. -/
def isProbDist {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ x : Ω, 0 ≤ p x) ∧ (∑ x : Ω, p x = 1)

/-- The `k`-fold independent product distribution `p^⊗k` on `Fin k → Ω`. -/
noncomputable def prodDist {Ω : Type*} (k : ℕ) (p : Ω → ℝ) : (Fin k → Ω) → ℝ :=
  fun f => ∏ i : Fin k, p (f i)

/-- A statistical-distance reduction from a language `L : Inst → Prop` to distinguishing
`D x` from a reference distribution `U` with soundness/completeness error `ε`. -/
def isSDReduction {Inst Ω : Type*} [Fintype Ω]
    (L : Inst → Prop) (D : Inst → Ω → ℝ) (U : Ω → ℝ) (ε : ℝ) : Prop :=
  (∀ x, L x → 1 - ε ≤ tvDist (D x) U) ∧ (∀ x, ¬ L x → tvDist (D x) U ≤ ε)

/-- Feasibility of simultaneous YES-instance decoding (`τY * σ < 1`) and NO-instance
smoothing (`√N / τN ≤ σ`) at noise parameter `σ > 0`. -/
def isSmoothingRegime (N : ℕ) (τY τN σ : ℝ) : Prop :=
  0 < τY ∧ 0 < τN ∧ 0 < σ ∧ τY * σ < 1 ∧ Real.sqrt (N : ℝ) / τN ≤ σ

end OpenProblems.SDBarrier
