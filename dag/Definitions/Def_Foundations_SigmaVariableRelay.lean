import Definitions.Def_Foundations_SigmaVariablePacket
import Definitions.Def_Foundations_SigmaPassiveGame
/-! # The native Sigma simulator drives adaptive identification transcripts
Boneh–Shoup Theorem 19.15. The clock bounds the raw simulator output and its
decoded fields; no output-format or transcript-width assumption is required. -/
namespace Foundations.SigmaVariableRelay
open SigabaNeo Cslib SigmaProtocol SigmaShares SigmaVariablePacket ShamirRoot RSAHashStages RSAHashWires
open scoped ENNReal
noncomputable def cap (J : Impl sig) (P Y h : ℕ) := (J.machine Alg.simulate).time+P+Y+h
noncomputable def adapter (J : Impl sig) (pw : W) (P Y h : ℕ) : Machine :=
  (save [h,P,Y] (tuple [.literal pw,.reg 2,.reg 0]) (SigmaParallel.stage (J.machine Alg.simulate))).M.andThenLin
    (machine (cap J P Y h))
theorem run (R : Relation) (s : Params) (J : Impl sig) (hdr c : W) (y : R.Y) :
    (adapter J (paramsWord R s) hdr.length (R.encY y).length c.length).run (encodeTuple [c,hdr,R.encY y])=
      (SigmaProtocol.simulate s J y c).map (fun a => encodeTuple [a.1,c,a.2]) := by
  let arg := tuple [.literal (paramsWord R s),.reg 2,.reg 0]
  let key := R.encY y
  have mid := GQTape.save_law [c.length,hdr.length,key.length] arg (SigmaParallel.stage (J.machine Alg.simulate))
    [c,hdr,key] rfl
  simp only [arg,eval_tuple,List.map_cons,List.map_nil,eval,List.map_id,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at mid
  rw [adapter,Machine.run_andThenLin,mid,PMF.bind_map]
  simp only [SigmaProtocol.simulate,out2,Impl.run,PMF.map_comp]
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  have bound := MLoop.length_le_time_of_mem_run (J.machine Alg.simulate) _ a ha
  apply law <;> dsimp only [cap,key] <;> omega
theorem passive (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params) (I : Impl ID.sig)
    (hz : SpecialSHVZK R s J) (Y : ℕ) (y : W → R.Y) (x : W → R.X)
    (keys : ∀ a∈(ID.gen p I).support,R.rel (x a.2) (y a.1) ∧ a.1.length=Y ∧ R.encY (y a.1)=a.1)
    (lawID : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=
      (convLaw s J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2]))
    (A : Machine 4) (event : Set (W × ID.GameState)) :
    let P := (ID.paramsWord p).length
    let M := IDFixedChallengeRelay.publicSampler P Y s.chalLen (adapter J (paramsWord R s) P Y s.chalLen)
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event≤
      (ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M (limbs2 P Y) (IDRelayGame.replyLimit I M) A)).toOuterMeasure event+
      A.time*((2:ℝ≥0∞)^s.secBits)⁻¹ := by
  apply IDFixedChallengeRelay.reduction _ _ _ _ _ _ (fun vk sk c => (honestGiven s J (x sk) (y vk) c).map fun v => encodeTuple [v.1,c,v.2])
    (fun a ha => (keys a ha).2.1)
  · intro a ha
    rw [lawID a ha,convLaw,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def]
  · intro a ha c hc
    have sim := run R s J (ID.paramsWord p) c (y a.1)
    rw [(keys a ha).2.2,(keys a ha).2.1,hc] at sim
    rw [sim]
    apply SigmaExpectation.weighted
    intro E
    simp only [PMF.toOuterMeasure_map_apply]
    exact ((hz.2 _ _ (keys a ha).1 c hc) _).symm
end Foundations.SigmaVariableRelay
