import Definitions.Def_Foundations_FSBatchRecordAgreement

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol FSCCASaved FSCCAReplayRecords FSMixedDecrypt FSElGamalPublicBatch
open Probability OracleComp
open Foundations.FSBatchRecordAgreement

theorem solution (P : DLog.ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (hv : P.Valid) (n coins : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    (u : Schnorr.Stmt P) (xs : List Word) (m : ℕ) (fs : Fin m → Option Fr) (v : Fin m → Record)
    (src : ∀ i,v i ∈ (sample h pp I b (FSElGamalResponse.select P) ((Schnorr.rel P).encY u) n (some xs) (fs i)).support)
    (ct : FSMixedDecrypt.Cipher P) (c : Word) (hc : IsChal p c)
    (accept : FSElGamalResponse.checks P ((Schnorr.rel P).encY ct.v) ct.t c ct.z=true)
    (item : FSElGamalResponse.packet ((Schnorr.rel P).encY ct.v) ((Schnorr.rel P).encY ct.e) ct.t ct.z∈xs)
    (idx : Fin m) (fr : Fr) (hf : fs idx=some fr) (addr : fr.1.1.2=point P ((Schnorr.rel P).encY u) ct)
    (ans : fr.2=c) (ok : missed (v idx)=false) : verified P p coins u (List.ofFn v) ct c := by
  apply FSBatchRecordAgreement.verified_at <;> assumption
