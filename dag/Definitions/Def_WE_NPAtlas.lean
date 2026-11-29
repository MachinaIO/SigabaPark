import Mathlib

/-!
# Post-Quantum Witness Encryption: Unexplored NP-Complete Problems Atlas

This module defines the algebraic cores of three NP-complete problems for the
Post-Quantum Witness Encryption (PQ-WE) comparative atlas:

1. **Gap-3LIN_q / Nearest Codeword Problem (Håstad 2001):**
   * `isParityCheck HA A` states `HA * A = 0` over `ZMod q`.
   * `gap3linCipher α b A s e` forms the LPN/LWE-style syndrome ciphertext `α • b + A.mulVec s + e`.
2. **Permuted Kernel Problem (PKP, Shamir 1989):**
   * `l1NormInt v` measures the integer `ℓ₁` norm of `v : Fin N → ℤ`.
   * `permuteVec π v` applies a coordinate permutation `π : Equiv.Perm (Fin N)` to `v`.
3. **Multivariate Quadratic (MQ) / Degree-2 Expander Label Cover Linearization:**
   * `quadEval Q X` evaluates the Frobenius inner product `∑ i, ∑ j, Q i j * X i j` over `ZMod q`.
   * `rankOneMatrix x` forms the rank-1 outer product matrix `(x i * x j)_{i, j}` over `ZMod q`.
-/

namespace AdvancedEncryption.WE.NPAtlas

/-- Parameter bundle for the PQ-WE NP-Complete Atlas constructions. -/
structure Params where
  q : ℕ
  N : ℕ
  m : ℕ
  n : ℕ
  k : ℕ

/-- Parity-check relation `HA * A = 0` over `ZMod q` for Gap-3LIN_q / Nearest Codeword Problem. -/
def isParityCheck {q k N n : ℕ}
    (HA : Matrix (Fin k) (Fin N) (ZMod q))
    (A : Matrix (Fin N) (Fin n) (ZMod q)) : Prop :=
  HA * A = 0

/-- Syndrome-cancellable Gap-3LIN_q ciphertext `α • b + A * s + e` over `ZMod q`. -/
def gap3linCipher {q N n : ℕ}
    (α : ZMod q)
    (b : Fin N → ZMod q)
    (A : Matrix (Fin N) (Fin n) (ZMod q))
    (s : Fin n → ZMod q)
    (e : Fin N → ZMod q) : Fin N → ZMod q :=
  α • b + A.mulVec s + e

/-- The integer `ℓ₁` norm of a vector `v : Fin N → ℤ`. -/
def l1NormInt {N : ℕ} (v : Fin N → ℤ) : ℕ :=
  ∑ i : Fin N, (v i).natAbs

/-- Coordinate permutation `i ↦ v (π i)` for the Permuted Kernel Problem (PKP). -/
def permuteVec {N : ℕ} (π : Equiv.Perm (Fin N)) (v : Fin N → ℤ) : Fin N → ℤ :=
  fun i => v (π i)

/-- Linearized quadratic form evaluation `⟨Q, X⟩ = ∑ i, ∑ j, Q i j * X i j` over `ZMod q`. -/
def quadEval {q n : ℕ}
    (Q : Matrix (Fin n) (Fin n) (ZMod q))
    (X : Matrix (Fin n) (Fin n) (ZMod q)) : ZMod q :=
  ∑ i : Fin n, ∑ j : Fin n, Q i j * X i j

/-- Rank-1 outer product matrix `x x^T` over `ZMod q` for MQ / degree-2 constraints. -/
def rankOneMatrix {q n : ℕ} (x : Fin n → ZMod q) : Matrix (Fin n) (Fin n) (ZMod q) :=
  Matrix.of (fun i j => x i * x j)

end AdvancedEncryption.WE.NPAtlas
