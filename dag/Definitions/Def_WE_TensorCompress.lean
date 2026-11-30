import Mathlib

namespace AdvancedEncryption.WE.TensorCompress

/-- Parameters for rectangular 3-tensor / matrix-code compression over a prime field `ZMod q`. -/
structure Params where
  q : ℕ
  d : ℕ
  L : ℕ

/-- Square matrix-code equivalence action `M ↦ A * M * B`. -/
def squareAction {K : Type*} [CommRing K] {d : ℕ}
    (A B M : Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K :=
  A * M * B

/-- Rectangular `2 × 2` tensor compression `M ↦ A * M * B`. -/
def rectCompress {K : Type*} [CommRing K] {d : ℕ}
    (A : Matrix (Fin 2) (Fin d) K) (B : Matrix (Fin d) (Fin 2) K)
    (M : Matrix (Fin d) (Fin d) K) : Matrix (Fin 2) (Fin 2) K :=
  A * M * B

/-- Linear combination `∑ j, w j • M j` of an `L`-tuple of `d × d` matrices. -/
def linComb {K : Type*} [CommRing K] {d L : ℕ}
    (w : Fin L → K) (M : Fin L → Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K :=
  ∑ j : Fin L, w j • M j

/-- Outer-product rank-at-most-one predicate `X = u vᵀ`. -/
def isRankOne {K : Type*} [CommRing K] {d : ℕ}
    (u v : Fin d → K) (X : Matrix (Fin d) (Fin d) K) : Prop :=
  X = Matrix.of (fun i j => u i * v j)

/-- Stacked row `(A * M_j)_t ∈ K^d` indexed by `(t, j) ∈ Fin 2 × Fin L`. -/
def stackedRow {K : Type*} [CommRing K] {d L : ℕ}
    (A : Matrix (Fin 2) (Fin d) K) (M : Fin L → Matrix (Fin d) (Fin d) K)
    (p : Fin 2 × Fin L) : Fin d → K :=
  fun c => ∑ r : Fin d, A p.1 r * M p.2 r c

/-- Adjugate-trace pairing `tr(adj(Z) * dZ)` for `2 × 2` matrices, representing the differential of `det` at `Z`. -/
def adj2Trace {K : Type*} [CommRing K]
    (Z dZ : Matrix (Fin 2) (Fin 2) K) : K :=
  Z 1 1 * dZ 0 0 - Z 0 1 * dZ 1 0 - Z 1 0 * dZ 0 1 + Z 0 0 * dZ 1 1

end AdvancedEncryption.WE.TensorCompress
