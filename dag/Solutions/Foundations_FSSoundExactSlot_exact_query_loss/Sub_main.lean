import Definitions.Def_Foundations_FSSoundExactSlot

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol FSSavedRun FSHistorySound FSSoundDispatch FiatShamirROMSound FSFinalPort FSOnlineBound
open scoped ENNReal
open Foundations.FSSoundExactSlot

theorem solution  (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (params : NIProof.Params) (J : ROMNIProof.Implementation) (law : FiatShamirROMVerifierLaw.Law h R p I params J)
    (len : h.outLen=p.chalLen) (A : Machine 1) (Q : ℕ)
    (budget : (A.machine.runOracle A.time (NIProof.paramsWord R params)).IsQueryBounded Q) :
    ∃ j : Fin (Q+1), let B := FSOnlineSound.fixed h A j.val
      B.cost ≤ 100*(Q+2)^2*((FSFinalPort.cap h A+29)*(2*(A.time+2)^2*A.cost)) ∧
      (ROMNIProof.experiment h R params J A).toOuterMeasure {r | r.2=[true] ∧ ∃ y : R.Y, r.1=some (R.encY y) ∧ ¬R.InL y} ≤
      (Q+1 : ℕ)*((B.runWith (FSOnlineSound.service h A (fun _ => uniformWord p.chalLen))
        (NIProof.paramsWord R params) (empty,none)).toOuterMeasure (wins R p I)) := by
  classical
  exact FSSoundExactSlot.sharp h R p I params J law len A Q budget
