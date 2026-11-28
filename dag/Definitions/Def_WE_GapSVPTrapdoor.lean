import Mathlib

open scoped Matrix

namespace AdvancedEncryption.WE.GapSVPTrapdoor

structure Params where
  q : ℕ
  k : ℕ
  m : ℕ
  d : ℕ
  n : ℕ
  tau : ℕ
  σ : ℚ

def ct1 {q k m d : ℕ}
    (S_aug : Matrix (Fin d) (Fin k) (ZMod q))
    (A : Matrix (Fin k) (Fin m) (ZMod q))
    (B : Matrix (Fin d) (Fin d) (ZMod q))
    (E : Matrix (Fin d) (Fin m) (ZMod q)) :
    Matrix (Fin d) (Fin m) (ZMod q) :=
  S_aug * A + Bᵀ * E

def ct2 {q k n : ℕ}
    (S0 : Matrix (Fin 1) (Fin k) (ZMod q))
    (U : Matrix (Fin k) (Fin n) (ZMod q))
    (E' : Matrix (Fin 1) (Fin n) (ZMod q))
    (mu : Matrix (Fin 1) (Fin n) (ZMod q)) :
    Matrix (Fin 1) (Fin n) (ZMod q) :=
  S0 * U + E' + mu

def decResidual {q m d n : ℕ}
    (V : Matrix (Fin d) (Fin 1) (ZMod q))
    (R : Matrix (Fin m) (Fin m) (ZMod q))
    (GinvU : Matrix (Fin m) (Fin n) (ZMod q))
    (C1 : Matrix (Fin d) (Fin m) (ZMod q))
    (C2 : Matrix (Fin 1) (Fin n) (ZMod q)) :
    Matrix (Fin 1) (Fin n) (ZMod q) :=
  C2 - Vᵀ * C1 * R * GinvU

def witnesslessAttack {q m n : ℕ}
    (R : Matrix (Fin m) (Fin m) (ZMod q))
    (GinvU : Matrix (Fin m) (Fin n) (ZMod q))
    (C1_plain : Matrix (Fin 1) (Fin m) (ZMod q))
    (C2 : Matrix (Fin 1) (Fin n) (ZMod q)) :
    Matrix (Fin 1) (Fin n) (ZMod q) :=
  C2 - C1_plain * R * GinvU

end AdvancedEncryption.WE.GapSVPTrapdoor
