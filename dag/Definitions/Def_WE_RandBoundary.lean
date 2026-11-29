import Mathlib

/-!
# Single-Shot Randomization Barriers for Lattice LOHE Witness Encryption

This module defines the linear-algebraic and smoothing-parameter predicates used to
formalize the fundamental barriers to per-encryption `B`-randomization of a fixed
worst-case `q`-ary dual-lattice parity-check matrix `H ∈ ℤ_q^{N × m}`:

* `Params` collects the ambient dimensions, gap thresholds, and noise width.
* `lweSample A Z E` forms `A * Z + E` over `ZMod q`.
* `isGPVPreimage R A H` captures a GPV preimage relation `R^T * A = H (mod q)`.
* `isLeftTransform L Linv H Hrand` captures a publicly invertible left transform `Hrand = L * H`.
* `smoothingFeasible N τY τN σ` captures simultaneous YES-instance decryption (`τY * σ < 1`)
  and NO-instance smoothing (`√N / τN ≤ σ`).
-/

namespace AdvancedEncryption.WE.RandBoundary

/-- Parameters for the lattice LOHE randomization-boundary analysis. -/
structure Params where
  q : ℕ
  N : ℕ
  m : ℕ
  k : ℕ
  n : ℕ
  τY : ℕ
  τN : ℕ
  σ : ℚ

/-- One-time matrix LWE sample `A * Z + E` over `ZMod q`. -/
def lweSample {q N m n : ℕ}
    (A : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin N) (Fin n) (ZMod q)) : Matrix (Fin N) (Fin n) (ZMod q) :=
  A * Z + E

/-- GPV preimage linking relation `R^T * A = H` over `ZMod q`. -/
def isGPVPreimage {q k N m : ℕ}
    (R : Matrix (Fin k) (Fin N) (ZMod q))
    (A : Matrix (Fin k) (Fin m) (ZMod q))
    (H : Matrix (Fin N) (Fin m) (ZMod q)) : Prop :=
  R.transpose * A = H

/-- Invertible left-multiplication randomization `Hrand = L * H` with `Linv * L = 1`. -/
def isLeftTransform {q N m : ℕ}
    (L Linv : Matrix (Fin N) (Fin N) (ZMod q))
    (H Hrand : Matrix (Fin N) (Fin m) (ZMod q)) : Prop :=
  Linv * L = 1 ∧ Hrand = L * H

/-- Feasibility of simultaneous YES-instance decoding (`τY * σ < 1`) and NO-instance
lattice smoothing (`√N / τN ≤ σ`) at noise scale `σ > 0`. -/
def smoothingFeasible (N : ℕ) (τY τN σ : ℝ) : Prop :=
  0 < τY ∧ 0 < τN ∧ 0 < σ ∧ τY * σ < 1 ∧ Real.sqrt (N : ℝ) / τN ≤ σ

end AdvancedEncryption.WE.RandBoundary
