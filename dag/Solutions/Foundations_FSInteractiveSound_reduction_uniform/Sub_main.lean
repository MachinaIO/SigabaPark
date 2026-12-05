import Definitions.Def_Foundations_FSInteractiveSound

open Foundations SigabaNeo Cslib
open Foundations.SigmaProtocol Foundations.ROM Foundations.FiatShamirROMSound Foundations.SigmaSoundness
open scoped ENNReal

theorem solution (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (len : h.outLen=p.chalLen) (ε : ℝ≥0∞)
    (sound : ∀ a : Strategy R, (SigmaSoundness.game p I (PMF.pure a)).toOuterMeasure {true} ≤ ε)
    (A : Machine 1) (input : Word) :
    (execution h A input).toOuterMeasure {r | forgery h R p I r.1} ≤ (A.time+1 : ℕ)*ε := by
  exact FSInteractiveSound.reduction R p I h len ε sound A input
