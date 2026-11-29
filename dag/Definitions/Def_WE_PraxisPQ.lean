import Mathlib

namespace AdvancedEncryption.WE.PraxisPQ

/-- Concrete parameter bundle for Post-Quantum Praxis width-2 factorized
witness encryption with bounded decryption search. -/
structure Params where
  q : ℕ
  d1 : ℕ
  d2 : ℕ
  T : ℕ
  Be : ℕ
  deriving DecidableEq, Repr

/-- Width-2 factorized matrix `M = L * Rᵀ` over `ZMod q`, compressing a `d1 × d2`
matrix to `2 * (d1 + d2)` elements. -/
def width2Matrix {q d1 d2 : ℕ}
    (L : Matrix (Fin d1) (Fin 2) (ZMod q))
    (R : Matrix (Fin d2) (Fin 2) (ZMod q)) :
    Matrix (Fin d1) (Fin d2) (ZMod q) :=
  L * R.transpose

/-- Depth-1 noisy degree-2 product `(u + eL) * (v + eR)` over `ZMod q`. -/
def noisyDeg2Eval {q : ℕ} (u v eL eR : ZMod q) : ZMod q :=
  (u + eL) * (v + eR)

/-- Exact degree-2 noise expansion term `u * eR + eL * v + eL * eR` over `ZMod q`. -/
def deg2NoiseTerm {q : ℕ} (u v eL eR : ZMod q) : ZMod q :=
  u * eR + eL * v + eL * eR

/-- Union-bound soundness error `T * pfa` over `T` bounded decryption trials,
each with per-trial false-accept probability `pfa`. -/
def unionSoundness (T : ℕ) (pfa : ℚ) : ℚ :=
  (T : ℚ) * pfa

end AdvancedEncryption.WE.PraxisPQ
