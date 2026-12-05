import Definitions.Def_Foundations_FSRecordUnmask

/-! # Native signed ElGamal decryption from an actual retained ROM replay
A successful retry at the ciphertext address suffices to run the serialized
Schnorr extractor and signed modular power on the public key. No ideal
decryption oracle or secret key is passed to this continuation tape. -/
namespace Foundations.FSRecordRecovery
open SigabaNeo Cslib ROM SigmaProtocol DLog FSCCAReplayRecords FSCCASaved FSElGamalPublicBatch GQTape
variable (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params)
variable (I : ROMPKE.Implementation) (b : Bool)
theorem law (hv : P.Valid) (coins n B secret : ℕ) (cap : 2^p.chalLen≤P.q) (hlen : h.outLen=p.chalLen)
    (u e : U P.p) (key : (u : ZMod P.p)=Schnorr.gen P^secret) (seen : Seen) (fr : Fr) (v : Schnorr.Stmt P) (t c z d w : Word)
    (addr : fr.1.1.2=FSElGamalResponse.address (word P.width u) ((Schnorr.rel P).encY v) (Schnorr.grp P (e : ZMod P.p).val) t)
    (lc : IsChal p fr.2)
    (mem : Record.attempted fr.1.1.2 c z (some (d,some w)) ∈
      (sample h pp I b (FSElGamalResponse.select P) (word P.width u) n seen (some fr)).support)
    (fit : (encodeTuple [FSRecordUnmask.input P p ⟨v,e,t,c,z,d,w⟩,word P.width u,word P.width e]).length≤B) :
    (FSRecordUnmask.machine P p coins B).run
      (encodeTuple [FSRecordUnmask.input P p ⟨v,e,t,c,z,d,w⟩,word P.width u,word P.width e])=
    PMF.pure (encodeTuple [Schnorr.grp P (((e : ZMod P.p)*((v.val : ZMod P.p)^secret)⁻¹)).val]) :=
  FSRecordUnmask.law P hv p coins B secret cap u e _ key rfl
    (FSCCARecordDecrypt.valid P p h pp I b _ hv coins n cap hlen seen fr v e t c z d w addr lc mem) fit
end Foundations.FSRecordRecovery
