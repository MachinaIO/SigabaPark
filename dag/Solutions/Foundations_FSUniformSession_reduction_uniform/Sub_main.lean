import Definitions.Def_Foundations_FSUniformSession

open Foundations SigabaNeo Cslib
open Foundations.FSUniformSession Foundations.ROM Foundations.DLog Foundations.SigmaProtocol
open scoped ENNReal

theorem solution  (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) (A : Machine 1) :
    let k := Nat.clog 2 (A.time+1)
    (ROMNIProof.experiment h R params J A).toOuterMeasure
      {r | r.2=[true] ∧ ∃ a : R.Y, r.1=some (R.encY a) ∧ ¬R.InL a} ≤
      (2^k : ℕ)*(game h p A (NIProof.paramsWord R params) k).toOuterMeasure (FSOneSession.Wins R p I) := by
  exact FSUniformSession.stable h R p I params J law len A
