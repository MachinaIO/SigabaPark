import Definitions.Def_Foundations_FSLocalHash
import Definitions.Def_Foundations_FSIndexTape

/-! # Single interactive challenge with private, tape-simulated ROM queries
The guessed prefix and the resumed source use the same fixed-capacity local
hash service. A separate deterministic tape inserts the verifier's reply in
that cache. All random bits used by the slot sampler and in-domain ROM calls
are drawn by the displayed machines. -/
namespace Foundations.FSLocalSession
open SigabaNeo Cslib ROM SigmaProtocol FSHistorySound FSSavedRun FiatShamirROMSound
open scoped ENNReal

noncomputable def answer (h : ROM.Params) (A : Machine 1) (j : ℕ) (cut : FSOneSession.Saved) (c : Word) :
    PMF (Option Word) := match cut with
  | .inl _ => PMF.pure none
  | .inr (q,s,k) => if fresh h q s then
      ((FSCacheTape.given j (FSPrefixSpace.room h j)).run (encodeTuple [q.2,FSCacheTape.wire s.table,c])).bind fun w =>
        let (d,s') := FSNativeSession.unpack s q w
        (ProbOracleComp.runWith (FSLocalHash.service h (A.time+1)) (k d) s').bind fun r =>
          ((FSSessionReplyTape.machine (FSSessionBounds.room h A)).run
            (encodeTuple (FSSessionReplyTape.fields q.2 c r.1))).map FSNativeSession.untag
    else PMF.pure none

theorem answer_eq (h : ROM.Params) (A : Machine 1) (x : Word) (j : ℕ) (cut : FSOneSession.Saved)
    (pre : cut ∈ (pause (O h) (client A x) empty j).support) (c : Word) (hc : c ∈ (uniformWord h.outLen).support) :
    answer h A j cut c=FSUniformSession.answer h A j cut c := by
  rcases cut with _ | ⟨q,s,k⟩
  · rfl
  · simp only [answer,FSUniformSession.answer]
    split
    · rename_i ok
      have len := BitString.length_of_mem_support_uniformList hc
      rw [FSPrefixSpace.install h _ j q s k pre ok c len,PMF.pure_bind,FSNativeSession.unpack_eq]
      obtain ⟨hj,keep⟩ := FSLocalHash.remaining h (client_bounded A x) empty j q s k pre
      obtain ⟨count,bytes⟩ := FSPrefixSpace.storeBound h _ empty j q s k pre
      have gs : FSLocalHash.Good h j s := ⟨by simpa [empty] using count,by simpa [FSCacheTape.wire,FSCacheTape.tagged,empty,encodeTuple] using bytes⟩
      have hit : (c,install q s c) ∈ (O h q s).support := by
        rw [draw h q s ok]; exact (PMF.mem_support_map_iff ..).mpr ⟨c,hc,rfl⟩
      rw [FSLocalHash.run h _ (keep c) (j+1) (by omega) _ (FSLocalHash.grow h q s j gs _ hit)]
      rw [PMF.pure_bind,FSNativeSession.unpack_eq]
    · rfl

noncomputable def atIndex (h : ROM.Params) (p : SigmaProtocol.Params) (A : Machine 1) (x : Word) (j : ℕ) :=
  (FSNativeSnapshot.save A.machine (FSLocalHash.service h (A.time+1)) FSNativeSession.finish A.time
      (A.machine.initialConfig x) empty j).bind fun n =>
    let cut := FSNativeSnapshot.decode A.machine FSNativeSession.finish n
    (FSMultiReplay.row p.chalLen (answer h A j cut)).map (cut,·)

theorem index_eq (h : ROM.Params) (p : SigmaProtocol.Params) (len : h.outLen=p.chalLen)
    (A : Machine 1) (x : Word) (j : ℕ) :
    atIndex h p A x j=FSIndexTape.atIndex h p A x j := by
  let dec := FSNativeSnapshot.decode (σ:=ROM.State) A.machine FSNativeSession.finish (input:=x)
  let saved := fun oracle => FSNativeSnapshot.save A.machine oracle FSNativeSession.finish A.time (A.machine.initialConfig x) empty j
  have push (O' : Port → StateT ROM.State PMF Word) (K : FSOneSession.Saved → PMF (FSOneSession.Saved × FSMultiReplay.Reply)) :
      (saved O').bind (fun n => K (dec n))=(pause O' (client A x) empty j).bind K := by
    rw [← show (saved O').map dec=pause O' (client A x) empty j from FSNativeSnapshot.initial A O' FSNativeSession.finish x empty j,PMF.bind_map]
    rfl
  unfold atIndex FSIndexTape.atIndex
  rw [push _ (fun cut => (FSMultiReplay.row p.chalLen (answer h A j cut)).map (cut,·)),
    push _ (fun cut => (FSMultiReplay.row p.chalLen (FSUniformSession.answer h A j cut)).map (cut,·)),
    FSLocalHash.pause_eq h _ (client_bounded A x) 0 (by omega) empty (FSLocalHash.initial h)]
  apply Probability.PMF.bind_congr_on_support
  intro cut pre
  apply congrArg (PMF.map (cut,·))
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [answer_eq h A x j cut pre c (len ▸ hc)]

noncomputable def game (h : ROM.Params) (p : SigmaProtocol.Params) (A : Machine 1) (x : Word) (k : ℕ) :=
  ((FSIndexTape.machine k).run []).bind (fun w => atIndex h p A x (BitString.binaryValue w))

theorem stable (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) (A : Machine 1) :
    let k := Nat.clog 2 (A.time+1)
    (ROMNIProof.experiment h R params J A).toOuterMeasure
      {r | r.2=[true] ∧ ∃ a : R.Y, r.1=some (R.encY a) ∧ ¬R.InL a} ≤
      (2^k : ℕ)*(game h p A (NIProof.paramsWord R params) k).toOuterMeasure (FSOneSession.Wins R p I) := by
  simpa only [FSIndexTape.game,game,index_eq h p len] using FSIndexTape.stable h R p I params J law len A
end Foundations.FSLocalSession
