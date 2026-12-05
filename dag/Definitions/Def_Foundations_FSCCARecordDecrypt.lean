import Definitions.Def_Foundations_FSCCAReplayRecords

/-! # Decrypting a signed ElGamal ciphertext from a retained ROM replay record
The original response is obtained from the first batch parser, and the second
from the actual retry distribution at its saved prefix. The committed Schnorr
extractor then recovers the plaintext for the ciphertext named by this address. -/
namespace Foundations.FSCCARecordDecrypt
open SigabaNeo Cslib ROM FSElGamalPublicBatch FSCCASaved FSCCAReplayRecords SigmaProtocol DLog
open Probability OracleComp FSElGamalSavedFork
variable (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params)
variable (I : ROMPKE.Implementation) (b : Bool) (pk : Word)
theorem valid (hv : P.Valid) (coins n : ℕ) (cap : 2^p.chalLen≤P.q) (hlen : h.outLen=p.chalLen)
    (seen : Seen) (fr : Fr) (v : Schnorr.Stmt P) (e : ZMod P.p) (t c z d w : Word)
    (addr : fr.1.1.2=FSElGamalResponse.address pk ((Schnorr.rel P).encY v) (Schnorr.grp P e.val) t)
    (lc : IsChal p fr.2)
    (mem : Record.attempted fr.1.1.2 c z (some (d,some w)) ∈
      (sample h pp I b (FSElGamalResponse.select P) pk n seen (some fr)).support) :
    FSElGamalBatch.Valid P p coins ⟨v,e,t,c,z,d,w⟩ := by
  unfold sample at mem
  cases old : seen.bind (FSElGamalResponse.select P pk fr.1.1.2 fr.2) with
  | none => simp [old] at mem
  | some z₀ =>
    simp only [old] at mem
    obtain ⟨r,hr,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
    obtain ⟨_,rfl,rfl,rfl⟩ := Record.attempted.inj eq
    rw [←row_eq P p h pp I b pk hlen] at hr
    unfold FSReplayFailure.again at hr
    rw [support_evalWith] at hr
    obtain ⟨good,src⟩ := mem_supportWith_retry hr
    rw [supportWith_query] at src
    obtain ⟨d₀,hd,hd'⟩ := (PMF.mem_support_bind_iff ..).mp src
    obtain ⟨w₀,hw,eq'⟩ := (PMF.mem_support_map_iff ..).mp hd'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
    refine ⟨lc,(BitString.length_of_mem_support_uniformList hd).trans hlen,good.1.symm,?_,?_⟩
    · cases he : seen with
      | none => simp [he] at old
      | some xs =>
        simp only [he,Option.bind_some] at old
        obtain ⟨item,_,hit⟩ := List.exists_of_findSome?_eq_some old
        rw [addr] at hit
        exact FSElGamalResponse.single_sound P hv p coins cap pk v _ t _ item _ lc hit
    · exact named P p h pp I b pk hv coins cap v _ t _ _ fr.1 addr hw
theorem correct (hv : P.Valid) (coins n secret : ℕ) (cap : 2^p.chalLen≤P.q) (hlen : h.outLen=p.chalLen)
    (seen : Seen) (fr : Fr) (v : Schnorr.Stmt P) (e : ZMod P.p) (t c z d w : Word)
    (addr : fr.1.1.2=FSElGamalResponse.address pk ((Schnorr.rel P).encY v) (Schnorr.grp P e.val) t)
    (lc : IsChal p fr.2)
    (mem : Record.attempted fr.1.1.2 c z (some (d,some w)) ∈
      (sample h pp I b (FSElGamalResponse.select P) pk n seen (some fr)).support) :
    FSElGamalBatch.recover P p coins (Schnorr.gen P^secret) ⟨v,e,t,c,z,d,w⟩ =
      PMF.pure (e*((v.val : ZMod P.p)^secret)⁻¹) := by
  exact FSElGamalBatch.one P hv p coins cap secret _ (valid P p h pp I b pk hv coins n cap hlen seen fr v e t c z d w addr lc mem)
end Foundations.FSCCARecordDecrypt
