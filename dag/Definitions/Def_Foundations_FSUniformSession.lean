import Definitions.Def_Foundations_FSSessionBounds

/-! # Stable ROM soundness with uniform tape budgets for challenge installation and response
Both second-phase machines are chosen from public ROM and machine parameters and
the preselected index. No tape description or clock depends on the realized cache,
candidate, verifier challenge, or runtime output lengths. -/
namespace Foundations.FSUniformSession
open Cslib SigabaNeo ROM SigmaProtocol FSHistorySound FSSavedRun FiatShamirROMSound
open scoped ENNReal

noncomputable def answer (h : ROM.Params) (A : Machine 1) (j : ℕ) (cut : FSOneSession.Saved) (c : Word) :
    PMF (Option Word) := match cut with
  | .inl _ => PMF.pure none
  | .inr (q,s,k) => if fresh h q s then
      ((FSCacheTape.given j (FSPrefixSpace.room h j)).run (encodeTuple [q.2,FSCacheTape.wire s.table,c])).bind fun w =>
        let (d,s') := FSNativeSession.unpack s q w
        (ProbOracleComp.runWith (O h) (k d) s').bind fun r =>
          ((FSSessionReplyTape.machine (FSSessionBounds.room h A)).run
            (encodeTuple (FSSessionReplyTape.fields q.2 c r.1))).map FSNativeSession.untag
    else PMF.pure none

theorem answer_eq (h : ROM.Params) (A : Machine 1) (x : Word) (j : ℕ) (cut : FSOneSession.Saved)
    (pre : cut ∈ (pause (O h) (client A x) empty j).support) (c : Word) (hc : c ∈ (uniformWord h.outLen).support) :
    answer h A j cut c=FSSavedRows.cont (O h) (fresh h) install FSOneSession.response cut c := by
  rcases cut with _ | ⟨q,s,k⟩
  · rfl
  · simp only [answer,FSSavedRows.cont]
    split
    · rename_i ok
      have len := BitString.length_of_mem_support_uniformList hc
      rw [FSPrefixSpace.install h _ j q s k pre ok c len,PMF.pure_bind,FSNativeSession.unpack_eq,← PMF.bind_pure_comp]
      apply Probability.PMF.bind_congr_on_support
      intro r hr
      have fit : q.2.length≤h.maxInput := by
        simp only [fresh,Bool.and_eq_true,decide_eq_true_eq] at ok;exact ok.1
      rw [FSSessionReplyTape.law _ q c s r.2 r.1 (FSSessionBounds.fields h A x q.2 c fit len.le r
        (FSSessionBounds.resumed h A x j q s k pre ok c hc r hr)),PMF.pure_map]
      change PMF.pure (FSNativeSession.untag (FSSessionReplyTape.result (FSOneSession.response q s c r))) =
        PMF.pure (FSOneSession.response q s c r)
      cases FSOneSession.response q s c r <;> rfl
    · rfl

noncomputable def game (h : ROM.Params) (p : SigmaProtocol.Params) (A : Machine 1) (x : Word) (k : ℕ) :=
  (Probability.PMF.uniformOfFintype (Fin (2^k))).bind fun i =>
    (FSNativeSnapshot.save A.machine (O h) FSNativeSession.finish A.time (A.machine.initialConfig x) empty i.val).bind fun n =>
      let cut := FSNativeSnapshot.decode A.machine FSNativeSession.finish n
      (FSMultiReplay.row p.chalLen (answer h A i.val cut)).map (cut,·)

theorem game_eq (h : ROM.Params) (p : SigmaProtocol.Params) (hl : h.outLen=p.chalLen) (A : Machine 1) (x : Word) (k : ℕ) :
    game h p A x k=FSOneSession.verifierSession h p A x k := by
  unfold game FSOneSession.verifierSession FSOneSession.start
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext i
  let saved := FSNativeSnapshot.save A.machine (O h) FSNativeSession.finish A.time (A.machine.initialConfig x) empty i.val
  let dec := FSNativeSnapshot.decode (σ:=ROM.State) A.machine FSNativeSession.finish (input:=x)
  have law : saved.map dec=pause (O h) (client A x) empty i.val :=
    FSNativeSnapshot.initial A _ FSNativeSession.finish x empty i.val
  rw [← law,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro n hn
  have pre : dec n ∈ (pause (O h) (client A x) empty i.val).support := by
    rw [← law]; exact (PMF.mem_support_map_iff ..).mpr ⟨n,hn,rfl⟩
  apply congrArg (PMF.map (dec n,·))
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [answer_eq h A x i.val (dec n) pre c (hl ▸ hc)]

theorem stable (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) (A : Machine 1) :
    let k := Nat.clog 2 (A.time+1)
    (ROMNIProof.experiment h R params J A).toOuterMeasure
      {r | r.2=[true] ∧ ∃ a : R.Y, r.1=some (R.encY a) ∧ ¬R.InL a} ≤
      (2^k : ℕ)*(game h p A (NIProof.paramsWord R params) k).toOuterMeasure (FSOneSession.Wins R p I) := by
  dsimp only;rw [game_eq h p len]
  exact FSOneSession.stable h R p I params J law len A

theorem costs : ∃ K : ℕ, ∀ (h : ROM.Params) (A : Machine 1) (j : ℕ),
    (FSCacheTape.given j (FSPrefixSpace.room h j)).cost ≤ K*(500*(j+1)*(32*(FSPrefixSpace.room h j+1)+1))^2 ∧
    (FSSessionReplyTape.machine (FSSessionBounds.room h A)).cost ≤ K*(100*(32*(FSSessionBounds.room h A+1)+1))^2 := by
  exact ⟨GGMHM.KM,fun h A j => ⟨FSCacheTape.given_cost ..,FSSessionReplyTape.cost ..⟩⟩
end Foundations.FSUniformSession
