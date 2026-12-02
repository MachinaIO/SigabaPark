import Mathlib

namespace AdvancedEncryption.WE.EncryptorVerifier

/-- Parameter bundle for an encryptor-as-verifier randomized folding instance:
`n` witness coordinates, `m` circuit/R1CS constraints, `k` folding challenges, and modulus `q`. -/
structure Params where
  n : ℕ
  m : ℕ
  k : ℕ
  q : ℕ

/-- One-shot randomized linear folding of an `m`-coordinate constraint residual vector `v`
by a `k × m` challenge matrix `R`. -/
def foldedEval {K : Type*} [CommSemiring K] {k m : ℕ}
    (R : Matrix (Fin k) (Fin m) K) (v : Fin m → K) : Fin k → K :=
  Matrix.mulVec R v

/-- Coordinatewise binary witness predicate `z ∈ {0, 1}^n`. -/
def isBinary {K : Type*} [Zero K] [One K] {n : ℕ} (z : Fin n → K) : Prop :=
  ∀ i, z i = 0 ∨ z i = 1

end AdvancedEncryption.WE.EncryptorVerifier
