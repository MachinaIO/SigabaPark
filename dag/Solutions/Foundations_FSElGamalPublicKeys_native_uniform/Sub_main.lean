import Definitions.Def_Foundations_FSElGamalPublicKeys

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalPublicKeys Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (hlen : h.outLen=p.chalLen) (A : Machine 3) (u : Word) (s : Session) (i : Fin A.time) :
    let O := observed h pp I b u FSCCAPublicReplay.dummy
    let x := PKE.view pp u
    let f := FSElGamalResponse.select P u
    (paths h pp I b u FSCCAPublicReplay.dummy f A s).map (fun v => v i) =
    (FSNativeSnapshot.save A.machine O (pure : Word → Split.Prog Query Word Word)
        A.time (A.machine.initialConfig x) (s,none) i.val).bind fun n =>
      let cut := FSNativeSnapshot.decode A.machine (pure : Word → Split.Prog Query Word Word) n
      (FSMultiReplay.row p.chalLen (FSElGamalSavedFork.resume P p h pp I b u cut)).map (cut,·) := by
  exact FSElGamalPublicKeys.nativeRow P p h pp I b hlen A u s i
