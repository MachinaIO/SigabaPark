import Definitions.Def_Foundations_FiatShamirROMSchnorr

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (hv : P.Valid)
    (p : SigmaProtocol.Params) (t : ℕ) (hc : 2^p.chalLen ≤ P.q) (ht : P.q*2^p.secBits ≤ 2^t)
    (x : (Schnorr.rel P).X) (u v e : (Schnorr.rel P).Y) (xy : (Schnorr.rel P).rel x v)
    (s : ROM.State) :
    let R := Schnorr.rel P
    let I := SchnorrM.SchnorrImpl.impl P p t
    let label := encodeTuple [R.encY u,R.encY v,R.encY e]
    let h : ROM.Params := ⟨14*P.width+8,p.chalLen⟩
    Probability.CloseTo (FiatShamirROMProgramming.real p I h x v s label)
      (FiatShamirROMProgramming.simulated p I v s label)
      (s.table.length*FiatShamirROMChaumPedersen.atom P.q t + ((2:ℝ≥0∞)^p.secBits)⁻¹) := by
  exact FiatShamirROMSchnorr.elgamal_challenge P hv p t hc ht x u v e xy s
