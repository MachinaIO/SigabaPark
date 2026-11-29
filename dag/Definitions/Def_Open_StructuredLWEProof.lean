import Mathlib

/-!
# Open Problem 3: Structured-LWE Pseudorandomness & Proof-Size Decoupling

This module defines pure lattice/Fourier and proof-complexity primitives for two
interconnected open problems underlying witness encryption from worst-case
`q`-ary dual-lattice `GapSVP` and refutation-indexed hybrid arguments:

* `Params` collects the modulus `q`, row dimension `N`, secret dimension `m`,
  sample width `n`, dual minimum distance threshold `τN`, and noise bound `B`.
* `linearMapEval v z` evaluates the inner product `∑ j, v j * z j` over `ZMod q`.
* `isNonzeroRow v` asserts that `v : Fin m → ZMod q` has at least one nonzero entry.
* `l1Norm w` computes the `ℓ₁` norm `∑ i, |w i|` of an integer vector `w : Fin N → ℤ`.
* `dualRow H w` computes `wᵀ H mod q` in `Fin m → ZMod q`.
* `hasLargeDualMin H τN` asserts that every nonzero integer vector `w` in the
  `q`-ary dual lattice `Λ_q^⊥(H)` has `ℓ₁` norm strictly exceeding `τN`.
* `boundedDistinguisherAdv D pReal pUnif` measures the distinguishing advantage
  `|∑ Y, D Y * (pReal Y - pUnif Y)|` of a test function `D` between two matrix
  distributions over `ZMod q`.
* `hybridChainBound S h ε` asserts that consecutive hybrids in a length-`S` chain
  `h : Fin (S + 1) → ℚ` differ by at most `ε`.
-/

namespace OpenProblems.StructuredLWEProof

/-- Concrete parameter tuple for Structured-LWE and proof-size decoupling. -/
structure Params where
  q : ℕ
  N : ℕ
  m : ℕ
  n : ℕ
  τN : ℕ
  B : ℕ

/-- Inner product `∑ j, v j * z j` over `ZMod q`. -/
def linearMapEval {q m : ℕ} (v z : Fin m → ZMod q) : ZMod q :=
  ∑ j : Fin m, v j * z j

/-- Predicate asserting that a row vector `v : Fin m → ZMod q` is nonzero. -/
def isNonzeroRow {q m : ℕ} (v : Fin m → ZMod q) : Prop :=
  ∃ j : Fin m, v j ≠ 0

/-- `ℓ₁` norm `∑ i, |w i|` of an integer vector `w : Fin N → ℤ`. -/
def l1Norm {N : ℕ} (w : Fin N → ℤ) : ℕ :=
  ∑ i : Fin N, (w i).natAbs

/-- Dual-lattice row combination `wᵀ H mod q`. -/
def dualRow {q N m : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (w : Fin N → ℤ) :
    Fin m → ZMod q :=
  fun j => ∑ i : Fin N, (w i : ZMod q) * H i j

/-- Predicate asserting that every nonzero vector in `Λ_q^⊥(H)` has `ℓ₁` norm `> τN`. -/
def hasLargeDualMin {q N m : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (τN : ℕ) : Prop :=
  ∀ w : Fin N → ℤ, (∃ i : Fin N, w i ≠ 0) → dualRow H w = 0 → τN < l1Norm w

/-- Distinguishing advantage `|∑ Y, D Y * (pReal Y - pUnif Y)|` over `ZMod q`. -/
def boundedDistinguisherAdv {q N n : ℕ} [NeZero q]
    (D : Matrix (Fin N) (Fin n) (ZMod q) → ℚ)
    (pReal pUnif : Matrix (Fin N) (Fin n) (ZMod q) → ℚ) : ℚ :=
  |∑ Y : Matrix (Fin N) (Fin n) (ZMod q), D Y * (pReal Y - pUnif Y)|

/-- Adjacent-step bound `|h (i + 1) - h i| ≤ ε` along a length-`S` hybrid chain. -/
def hybridChainBound (S : ℕ) (h : Fin (S + 1) → ℚ) (ε : ℚ) : Prop :=
  ∀ i : Fin S, |h i.succ - h i.castSucc| ≤ ε

end OpenProblems.StructuredLWEProof
