import Definitions.Def_Foundations_FSCCARecordDecrypt

open Foundations
open SigabaNeo Cslib ROM FSElGamalPublicBatch FSCCASaved FSCCAReplayRecords SigmaProtocol DLog
open Probability OracleComp FSElGamalSavedFork
open Foundations.FSCCARecordDecrypt

theorem solution (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : Word) (hv : P.Valid) (coins n secret : ℕ) (cap : 2^p.chalLen≤P.q) (hlen : h.outLen=p.chalLen)
    (seen : Seen) (fr : Fr) (v : Schnorr.Stmt P) (e : ZMod P.p) (t c z d w : Word)
    (addr : fr.1.1.2=FSElGamalResponse.address pk ((Schnorr.rel P).encY v) (Schnorr.grp P e.val) t)
    (lc : IsChal p fr.2)
    (mem : Record.attempted fr.1.1.2 c z (some (d,some w)) ∈
      (sample h pp I b (FSElGamalResponse.select P) pk n seen (some fr)).support) :
    FSElGamalBatch.recover P p coins (Schnorr.gen P^secret) ⟨v,e,t,c,z,d,w⟩ =
      PMF.pure (e*((v.val : ZMod P.p)^secret)⁻¹) := by
  apply FSCCARecordDecrypt.correct <;> assumption
