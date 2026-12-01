import Definitions.Def_Foundations_FSElGamalSavedFork

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalSavedFork Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun Foundations.ROM Foundations.DLog Foundations.SigmaProtocol Cslib.OracleComp
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : ROM.Word) {m : ℕ} (hv : P.Valid) (coins fuel secret : ℕ) (cap : 2^p.chalLen ≤ P.q)
    (fs : Fin m → FSElGamalBatch.Fork P) (fr : Fin m → Head Query St Word)
    (points : ∀ i, (fr i).1.2=FSElGamalResponse.address pk ((Schnorr.rel P).encY (fs i).v) (Schnorr.grp P (fs i).e.val) (fs i).t)
    (first : ∀ i, IsChal p (fs i).c ∧ Accepting (R:=Schnorr.rel P) p
      (SchnorrM.SchnorrImpl.impl P p coins) (fs i).v (fs i).t (fs i).c (fs i).z)
    (mem : (fun i => some ((fs i).d,some (fs i).w)) ∈
      (evalWith (fun i => FSMultiReplay.row p.chalLen (resume P p h pp I b pk (.inr (fr i))))
        (FSMultiReplay.batch (fun i => (fs i).c) fuel)).support) :
    FSElGamalBatch.batch P p coins (Schnorr.gen P ^ secret) (List.ofFn fs) =
      PMF.pure ((List.ofFn fs).map (FSElGamalBatch.decrypt P secret)) := by
  exact FSElGamalSavedFork.decrypt P p h pp I b pk hv coins fuel secret cap fs fr points first mem
