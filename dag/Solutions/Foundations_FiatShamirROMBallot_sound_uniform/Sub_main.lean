import Definitions.Def_Foundations_FiatShamirROMBallot

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution {q : ℕ} [Fact q.Prime] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [AddCommGroup C] [Fintype C] [DecidableEq C]
    (g : G) (ι : C ↪ ZMod q) (yw : ElGamalStatementSigma.Cipher G ↪ ROM.Word)
    (tw : ((G × G) × (G × G)) ↪ ROM.Word) (cw : C ↪ ROM.Word) (zw : (C × ZMod q × ZMod q) ↪ ROM.Word)
    (h : ROM.Params) (A : Machine 1) (input : ROM.Word) :
    (FiatShamirROMSound.execution h A input).toOuterMeasure
      {r | FiatShamirROMBallot.forgery g ι yw tw cw zw h r.1} ≤
      (A.time+1 : ℕ) * ((1 : ℝ≥0∞)/2^h.outLen) := by
  exact FiatShamirROMBallot.bound g ι yw tw cw zw h A input
