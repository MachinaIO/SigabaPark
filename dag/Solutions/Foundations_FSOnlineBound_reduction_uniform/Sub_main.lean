import Definitions.Def_Foundations_FSOnlineBound

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol FSSavedRun FSHistorySound FSSoundDispatch FiatShamirROMSound FSFinalPort
open scoped ENNReal
open Foundations.FSOnlineBound

theorem solution (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) (A : Machine 1) :
    let k := Nat.clog 2 (A.time+1)
    (ROMNIProof.experiment h R params J A).toOuterMeasure {r | r.2=[true] ∧ ∃ y : R.Y, r.1=some (R.encY y) ∧ ¬R.InL y} ≤
      (2^k : ℕ)*((FSOnlineSound.machine h A k).runWith
        (FSOnlineSound.service h A (fun _ => uniformWord p.chalLen)) (NIProof.paramsWord R params) (empty,none)).toOuterMeasure
        (wins R p I) := by
  apply FSOnlineBound.stable <;> assumption
