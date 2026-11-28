import Mathlib

namespace AdvancedEncryption.WE.MinRankLWE

/-- Concrete parameter tuple for Vector-Secret MinRank-LWE WE. -/
structure Params where
  q : ℕ
  k : ℕ
  n : ℕ
  d1 : ℕ
  d2 : ℕ
  L : ℕ
  m : ℕ
  σ : ℚ

/-- Dimension regime avoiding trivial `Y`-only Minkowski left-kernels (`L ≤ d1`, `d1 ≤ k`). -/
def Params.safeDimRegime (p : Params) : Prop :=
  p.L ≤ p.d1 ∧ p.d1 ≤ p.k

/-- Matrix-vector evaluation `M(r)` with `(j, i)`-entry `∑ b, M j i b * r b`. -/
def mrVec {q d1 d2 L : ℕ}
    (M : Fin L → Matrix (Fin d1) (Fin d2) (ZMod q))
    (r : Fin d2 → ZMod q) : Matrix (Fin L) (Fin d1) (ZMod q) :=
  fun j i => ∑ b : Fin d2, M j i b * r b

/-- First ciphertext component `X = S * A + E_X (mod q)`. -/
def encX {q k n d1 : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod q))
    (S : Matrix (Fin d1) (Fin k) (ZMod q))
    (E_X : Matrix (Fin d1) (Fin n) ℤ) : Matrix (Fin d1) (Fin n) (ZMod q) :=
  fun i l => (∑ t : Fin k, S i t * A t l) + (E_X i l : ZMod q)

/-- Second ciphertext component `Y = M(r) * S * A + E_Y (mod q)`. -/
def encY {q k n d1 d2 L : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod q))
    (M : Fin L → Matrix (Fin d1) (Fin d2) (ZMod q))
    (S : Matrix (Fin d1) (Fin k) (ZMod q))
    (r : Fin d2 → ZMod q)
    (E_Y : Matrix (Fin L) (Fin n) ℤ) : Matrix (Fin L) (Fin n) (ZMod q) :=
  fun j l =>
    (∑ i : Fin d1, mrVec M r j i * (∑ t : Fin k, S i t * A t l)) + (E_Y j l : ZMod q)

/-- Linear decryption/distinguishing test `(a^T Y - w^T X)_l`. -/
def linearTest {q n d1 L : ℕ}
    (a : Fin L → ZMod q)
    (w : Fin d1 → ZMod q)
    (X : Matrix (Fin d1) (Fin n) (ZMod q))
    (Y : Matrix (Fin L) (Fin n) (ZMod q))
    (l : Fin n) : ZMod q :=
  (∑ j : Fin L, a j * Y j l) - (∑ i : Fin d1, w i * X i l)

/-- Rank-one MinRank witness predicate `∑ j, a j * M j = u v^T` over `ZMod q`. -/
def IsRankOneWitness {q d1 d2 L : ℕ}
    (M : Fin L → Matrix (Fin d1) (Fin d2) (ZMod q))
    (a : Fin L → ZMod q)
    (u : Fin d1 → ZMod q)
    (v : Fin d2 → ZMod q) : Prop :=
  ∀ (i : Fin d1) (b : Fin d2), ∑ j : Fin L, a j * M j i b = u i * v b

/-- Secret-side linear combination coefficient for coordinate `t : Fin k` in `linearTest a w`. -/
def signalLinComb {q k d1 d2 L : ℕ}
    (M : Fin L → Matrix (Fin d1) (Fin d2) (ZMod q))
    (S : Matrix (Fin d1) (Fin k) (ZMod q))
    (r : Fin d2 → ZMod q)
    (a : Fin L → ZMod q)
    (w : Fin d1 → ZMod q)
    (t : Fin k) : ZMod q :=
  (∑ j : Fin L, a j * (∑ i : Fin d1, mrVec M r j i * S i t)) - (∑ i : Fin d1, w i * S i t)

end AdvancedEncryption.WE.MinRankLWE
