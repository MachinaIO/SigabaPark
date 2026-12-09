import Definitions.Def_Foundations_FSRecordRecovery

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol DLog FSCCAReplayRecords FSCCASaved FSElGamalPublicBatch GQTape
open Foundations.FSRecordRecovery

theorem Foundations.FSRecordRecovery.reduction_uniform (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (hv : P.Valid) (coins n B secret : ℕ) (cap : 2^p.chalLen≤P.q) (hlen : h.outLen=p.chalLen)
    (u e : U P.p) (key : (u : ZMod P.p)=Schnorr.gen P^secret) (seen : Seen) (fr : Fr) (v : Schnorr.Stmt P) (t c z d w : Word)
    (addr : fr.1.1.2=FSElGamalResponse.address (word P.width u) ((Schnorr.rel P).encY v) (Schnorr.grp P (e : ZMod P.p).val) t)
    (lc : IsChal p fr.2)
    (mem : Record.attempted fr.1.1.2 c z (some (d,some w)) ∈
      (sample h pp I b (FSElGamalResponse.select P) (word P.width u) n seen (some fr)).support)
    (fit : (encodeTuple [FSRecordUnmask.input P p ⟨v,e,t,c,z,d,w⟩,word P.width u,word P.width e]).length≤B) :
    (FSRecordUnmask.machine P p coins B).run
      (encodeTuple [FSRecordUnmask.input P p ⟨v,e,t,c,z,d,w⟩,word P.width u,word P.width e])=
    PMF.pure (encodeTuple [Schnorr.grp P (((e : ZMod P.p)*((v.val : ZMod P.p)^secret)⁻¹)).val]) := by sorry
