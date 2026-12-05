import Definitions.Def_Foundations_IDFixedChallengeRelay
import Definitions.Def_Foundations_GQIDPassiveTape
import Definitions.Def_Foundations_HomSigmaProtocol
/-! # Serializing the native Sigma simulator for the identification transcript relay
The challenge stays on the saved tape while the protocol simulator runs. The final
routing program interleaves its two output fields with that same challenge. -/
namespace Foundations.SigmaIDSimulation
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigmaProtocol ShamirRoot RSAHashWires RSAHashStages SigmaShares
abbrev W := List Bool
noncomputable def adapter (J : Impl sig) (pw : W) (P Y h T Z : ℕ) :=
  seq (save [h,P,Y] (tuple [.literal pw,.reg 2,.reg 0]) (SigmaParallel.stage (J.machine Alg.simulate)))
    (route [limbs2 T Z,h,P,Y] (tuple [firstField 0 T,.reg 1,secondField 0 T Z]))
theorem run (J : Impl sig) (pw idHeader key c : W) (T Z : ℕ) (D : PMF (W × W))
    (raw : (J.machine Alg.simulate).run (encodeTuple [pw,key,c])=D.map (fun a => encodeTuple [a.1,a.2]))
    (widths : ∀ a∈D.support,a.1.length=T ∧ a.2.length=Z) :
    (adapter J pw idHeader.length key.length c.length T Z).M.run (encodeTuple [c,idHeader,key])=
      D.map (fun a => encodeTuple [a.1,c,a.2]) := by
  let ks := [c.length,idHeader.length,key.length]
  let arg := tuple [.literal pw,.reg 2,.reg 0]
  have mid := GQTape.save_law ks arg (SigmaParallel.stage (J.machine Alg.simulate)) [c,idHeader,key] rfl
  simp only [arg,eval_tuple,List.map_cons,List.map_nil,eval,List.map_id,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at mid
  change _=((J.machine Alg.simulate).run (encodeTuple [pw,key,c])).map _ at mid
  rw [raw,PMF.map_comp] at mid
  rw [adapter,ShamirRoot.seq,Machine.run_andThenLin,mid,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  obtain ⟨lt,lz⟩ := widths a ha
  let xs := [encodeTuple [a.1,a.2],c,idHeader,key]
  have ft := firstField_eval xs 0 a.1 a.2 rfl
  have fz := secondField_eval xs 0 a.1 a.2 rfl
  rw [lt] at ft;rw [lt,lz] at fz
  have frame : (encodeTuple [a.1,a.2]).length=limbs2 T Z := (SigmaORView.len_report a).trans (by rw [lt,lz])
  change (route _ _).M.run (encodeTuple xs)=PMF.pure _
  rw [route_run _ _ xs (by simp [xs,frame])]
  simp only [eval_tuple,List.map_cons,List.map_nil,ft,fz,eval,List.map_id]
  rfl
open scoped ENNReal in
theorem passive (R : Relation) (s : Params) (J : Impl sig) (p : ID.Params) (I : Impl ID.sig)
    (Y T Z : ℕ) (sim : W → W → PMF (W × W)) (δ : ℝ≥0∞) (honest : W → W → W → PMF W)
    (width : ∀ a∈(ID.gen p I).support,a.1.length=Y)
    (law : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=(uniformWord s.chalLen).bind (honest a.1 a.2))
    (raw : ∀ a∈(ID.gen p I).support,∀ c : W,c.length=s.chalLen →
      (J.machine Alg.simulate).run (encodeTuple [paramsWord R s,a.1,c])=
        (sim a.1 c).map (fun v => encodeTuple [v.1,v.2]))
    (widths : ∀ a∈(ID.gen p I).support,∀ c : W,c.length=s.chalLen →
      ∀ v∈(sim a.1 c).support,v.1.length=T ∧ v.2.length=Z)
    (fixed : ∀ a∈(ID.gen p I).support,∀ c : W,c.length=s.chalLen →
      IDTranscriptError.Close (honest a.1 a.2 c) ((sim a.1 c).map fun v => encodeTuple [v.1,c,v.2]) δ)
    (A : Machine 4) (event : Set (W × ID.GameState)) :
    let P := (ID.paramsWord p).length
    let M := IDFixedChallengeRelay.publicSampler P Y s.chalLen (adapter J (paramsWord R s) P Y s.chalLen T Z).M
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event≤
      (ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M (limbs2 P Y) (IDRelayGame.replyLimit I M) A)).toOuterMeasure event+A.time*δ := by
  apply IDFixedChallengeRelay.reduction _ _ _ _ _ _ honest width law
  intro a ha c hc
  have eq := run J (paramsWord R s) (ID.paramsWord p) a.1 c T Z _ (raw a ha c hc) (widths a ha c hc)
  rw [width a ha,hc] at eq
  rw [eq]
  exact fixed a ha c hc
end Foundations.SigmaIDSimulation
