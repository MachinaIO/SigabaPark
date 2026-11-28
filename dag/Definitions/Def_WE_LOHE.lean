import Mathlib

/-!
# Witness Encryption from q-ary GapSVP and Zero-Free Zero-Testable Lattice LOHE

This module defines the algebraic core of a lattice witness encryption (WE) scheme
combining native `q`-ary dual-lattice GapSVP (`Λ_q^⊥(H)`) with Zero-Free Zero-Testable
Linear-Only Homomorphic Encryption (LOHE):

* `Params` collects the lattice dimensions, gap thresholds, decryption bound, and noise width.
* `l1Norm` measures the integer `ℓ₁` norm of a dual-lattice witness `w : Fin N → ℤ`.
* `InDualLattice H w` states `w^T H = 0 (mod q)`, i.e., `w ∈ Λ_q^⊥(H)`.
* `IsGapSVPNo H tauN` captures a NO instance of `q`-ary GapSVP: every nonzero vector in
  `Λ_q^⊥(H)` has `ℓ₁` norm strictly greater than `tauN`.
* `loheEnc H Z E` forms the one-time lattice LOHE ciphertext `Y = H * Z + E (mod q)`.
* `loheLinearEval w Y l` evaluates the `l`-th column of the linear combination `w^T Y`.
* `IsSmallMod` and `zeroTest` formalize the threshold zero-test across all `n` columns.
-/

namespace AdvancedEncryption.WE.LOHE

/-- Parameters for the q-ary GapSVP × Zero-Free Zero-Testable Lattice LOHE WE scheme. -/
structure Params where
  q : ℕ
  m : ℕ
  N : ℕ
  n : ℕ
  tauY : ℕ
  tauN : ℕ
  B_dec : ℕ
  σ : ℚ

/-- The `ℓ₁` norm of an integer vector `w : Fin N → ℤ`. -/
def l1Norm {N : ℕ} (w : Fin N → ℤ) : ℕ :=
  ∑ i : Fin N, (w i).natAbs

/-- Membership of `w : Fin N → ℤ` in the `q`-ary dual lattice `Λ_q^⊥(H)`. -/
def InDualLattice {q m N : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (w : Fin N → ℤ) : Prop :=
  ∀ j : Fin m, ∑ i : Fin N, (w i : ZMod q) * H i j = 0

/-- A NO instance of `q`-ary GapSVP in the `ℓ₁` norm: every nonzero vector in `Λ_q^⊥(H)` has
`ℓ₁` norm strictly greater than `tauN`. -/
def IsGapSVPNo {q m N : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (tauN : ℕ) : Prop :=
  ∀ w : Fin N → ℤ, w ≠ 0 → InDualLattice H w → tauN < l1Norm w

/-- One-time lattice LOHE encryption `Y = H * Z + E` over `ZMod q`. -/
def loheEnc {q m N n : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin N) (Fin n) ℤ) : Matrix (Fin N) (Fin n) (ZMod q) :=
  fun i l => (∑ j : Fin m, H i j * Z j l) + (E i l : ZMod q)

/-- Linear evaluation `(w^T Y)_l` over `ZMod q`. -/
def loheLinearEval {q N n : ℕ}
    (w : Fin N → ℤ)
    (Y : Matrix (Fin N) (Fin n) (ZMod q))
    (l : Fin n) : ZMod q :=
  ∑ i : Fin N, (w i : ZMod q) * Y i l

/-- Smallness predicate modulo `q`: `x` lies within `[-B, B]` modulo `q`. -/
def IsSmallMod (q B : ℕ) (x : ZMod q) : Prop :=
  x.val ≤ B ∨ q - B ≤ x.val

/-- Zero-test predicate on an `n`-column linear evaluation vector `t : Fin n → ZMod q`. -/
def zeroTest {n : ℕ} (q B_dec : ℕ) (t : Fin n → ZMod q) : Prop :=
  ∀ l : Fin n, IsSmallMod q B_dec (t l)

end AdvancedEncryption.WE.LOHE
