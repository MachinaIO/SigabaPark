import Mathlib

namespace AdvancedEncryption.WE.NTRULOHE

/-- Concrete parameter bundle for Zero-Free NTRU-LOHE over a cyclotomic ring
`R_q = Z_q[X]/(X^d + 1)`. -/
structure Params where
  q : ℕ
  N : ℕ
  d : ℕ
  Bh : ℕ
  Bg : ℕ
  deriving DecidableEq, Repr

/-- Zero-Free NTRU-LOHE ciphertext encoding `c = (g + z * x) * fInv` over any commutative ring `R`. -/
def ntruEnc {R : Type*} [CommRing R] (fInv z g x : R) : R :=
  (g + z * x) * fInv

/-- Zero-Free NTRU-LOHE zero-test key `p_zt = h * f`. -/
def ntruZeroTestKey {R : Type*} [CommRing R] (h f : R) : R :=
  h * f

/-- Homomorphic linear evaluation `∑ i : Fin N, w i * c i` over `Fin N`. -/
def ntruLinearEval {R : Type*} [CommRing R] {N : ℕ} (w c : Fin N → R) : R :=
  ∑ i : Fin N, w i * c i

/-- Zero-test evaluation `p_zt * cEval`. -/
def ntruZeroTest {R : Type*} [CommRing R] (pzt cEval : R) : R :=
  pzt * cEval

end AdvancedEncryption.WE.NTRULOHE
