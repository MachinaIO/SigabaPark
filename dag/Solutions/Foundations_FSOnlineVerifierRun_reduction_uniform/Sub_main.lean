import Definitions.Def_Foundations_FSOnlineVerifierRun

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol FSSavedRun FSHistorySound FSSoundDispatch FiatShamirROMSound FSFinalPort ROMHashImpl
open Foundations.FSOnlineVerifierRun

theorem solution (h : ROM.Params) (A : Machine 1) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (params : NIProof.Params)
    (J : ROMNIProof.Implementation) (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) :
    let k := Nat.clog 2 (A.time+1)
    let M := FSOnlineSound.machine h A k
    (ROMNIProof.experiment h R params J A).toOuterMeasure {r | r.2=[true] ∧ ∃ y : R.Y,r.1=some (R.encY y) ∧ ¬R.InL y} ≤
    (2^k : ℕ)*(M.runWith (FSOnlineVerifierRun.service h A (fun _ => uniformWord p.chalLen) M.time) (NIProof.paramsWord R params) (empty,none)).toOuterMeasure (FSOnlineBound.wins R p I) := by
  apply FSOnlineVerifierRun.soundness <;> assumption
