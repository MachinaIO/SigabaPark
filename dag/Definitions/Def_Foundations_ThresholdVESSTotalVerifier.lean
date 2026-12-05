import Definitions.Def_Foundations_ThresholdVESSRejectLaw
import Definitions.Def_Foundations_ThresholdVESSHashVerifier

/-! Public verification on arbitrary proof bytes within the declared packet clock.
Both outcomes retain the oracle state produced by the public hash request. -/
set_option maxHeartbeats 1500000
namespace Foundations.ThresholdVESSTotalVerifier
open SigabaNeo Cslib Cascade.PacketChain Cascade.PacketRoute ShamirRoot
open ThresholdGSProofStore (stateWord tableWord packed)
open Turing ThresholdVESSBitPlan
open ThresholdVESSHashVerifier (boardTail)
open ThresholdVESSFixedProof (salt raw)
open ThresholdVESSRejectLaw (A S Well candidate)
open ThresholdVESSBoardCheck (baseSize)
open ThresholdVESSMalformedRoutes
open SigabaNeo.Lattices.Algo

noncomputable def failHash (h : ROM.Params) (D m t : ℕ) := chain (ThresholdGSBoundedHash.stage h D m t) reject

theorem fail_run (h : ROM.Params) (D m t : ℕ) (st : ROM.State) (addr : List Bool)
    (hm : st.table.length≤m) (he : h.outLen≤t) (hx : addr.length≤t) (ht : (tableWord st.table).length≤t)
    (hi : (encodeTuple [[],stateWord st,addr]).length≤D) :
    (failHash h D m t).M.run (encodeTuple [[],stateWord st,addr]) =
      (ROM.hash h true addr st).map (fun z => encodeTuple [[false],stateWord z.2]) := by
  rw [←PMF.bind_pure_comp]
  apply map_chain _ _ _ _ packed (ThresholdGSBoundedHash.run h D m t [] addr st hm he hx ht hi)
  intro z _ fit
  exact reject_run _ _ _ fit

open Yao.PrepWriter GlueP in
noncomputable def forceBad (D : ℕ) := route D [1,2,3] (tuple [field D 2,field D 3,lit [true]])

open Yao.PrepWriter GlueP in
theorem force_run (D : ℕ) (flag good bad : List Bool) (h : (encodeTuple [flag,good,bad]).length≤D) :
    (forceBad D).M.run (encodeTuple [flag,good,bad])=PMF.pure (encodeTuple [good,bad,[true]]) := by
  rw [forceBad,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[flag,good,bad]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [value_tuple,field,slice,lit,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l good (by simp)),List.take_of_length_le (l bad (by simp))]

variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
noncomputable def machine (P k d w b n D m t : ℕ) (h : ROM.Params) (x : Fin N → ZMod q) :=
  let admissible := ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput
  let finish := fun C => Cascade.PacketBranch.stage C
    (SigmaParallel.stage (ThresholdVESSHashVerifier.machine P k d w b C m t h.outLen x)) (failHash h C m t)
  let choose := fun E => chain (if admissible then branch E else forceBad E) finish
  let parts := fun C => assemble C n (A N d w) (S N d b) (baseSize N d w) (baseSize N d w)
    (toBits b 0) (PrimeShamirTapeSchemes.pack b x)
  (chain (ThresholdVESSTotalParse.stage D) fun C => chain (parts C) fun E => chain (first E (CurveAnswer.eqStage E)) choose).M

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : ThresholdVESSBitPlan.Board (Additive H) N k d)

theorem run (w b n D m t : ℕ) (h : ROM.Params) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (bits : 2^h.outLen≤q) (wide : h.outLen≤b) (st : ROM.State) (sized : ROMHashImpl.Sized h st)
    (p : List Bool) (hm : st.table.length≤m) (ht : (tableWord st.table).length≤t) (he : h.outLen≤t)
    (hx : (ThresholdVESSPublicVerify.address H g pk x B w b p).length≤t)
    (hi : (encodeTuple [p,boardTail H g pk B w,stateWord st]).length≤D) :
    (machine P k d w b n D m t h x).run (encodeTuple [p,boardTail H g pk B w,stateWord st])=
      (ThresholdVESSPublicVerify.run H g pk x B w b n h p st).map (fun z => encodeTuple [[z.1],stateWord z.2]) := by
  let tail := boardTail H g pk B w
  let f := ThresholdVESSFixedProof.field p
  let good := encodeTuple [tail,f 0,f 1,f 2,f 3,salt p,stateWord st]
  let addr := ThresholdVESSPublicVerify.address H g pk x B w b p
  let bad := encodeTuple [[],stateWord st,addr]
  let cand := candidate N d w b n p
  let cap := ThresholdVESSSaltedCompleteness.cap N k d w b n
  have adr : addr=encodeTuple [encodeTuple [MultiTapeTM.frame (toBits b 0)++tail,PrimeShamirTapeSchemes.pack b x],f 0,salt p] := by
    simp only [addr,ThresholdVESSPublicVerify.address,ThresholdVESSProgrammedProof.addr,ThresholdVESSSaltedROM.statement,ThresholdVESSRawWires.fields,ZMod.val_zero]
    rfl
  apply pure_chain _ _ _ _ (ThresholdVESSTotalParse.run D p tail _ hi)
  intro fit
  have prep := assemble_run _ n (A N d w) (S N d b) (baseSize N d w) (baseSize N d w) (toBits b 0)
    (PrimeShamirTapeSchemes.pack b x) (f 0) (f 1) (f 2) (f 3) (salt p) p tail (stateWord st) fit
  rw [←adr] at prep
  change _=PMF.pure (encodeTuple [encodeTuple [p,cand],good,bad]) at prep
  apply pure_chain _ _ _ _ prep
  intro room
  generalize hc : (assemble _ _ _ _ _ _ _ _).bound=C at room ⊢
  have pair := (field_len _ _ (List.Mem.head _)).trans room
  have eqRun := ThresholdVESSFixedProof.compare C p cand ((field_len [p,cand] _ (by simp)).trans pair)
    ((field_len [p,cand] _ (by simp)).trans pair)
  have firstEq := first_run C (CurveAnswer.eqStage C) _ [good,bad] room
  rw [eqRun,PMF.pure_map] at firstEq
  apply pure_chain _ _ _ _ firstEq
  intro room'
  generalize hd : (first C (CurveAnswer.eqStage C)).bound=E at room' ⊢
  let flag := if p=cand ∧ cap≤h.maxInput then ([] : List Bool) else [true]
  have routeRun : ((if cap≤h.maxInput then branch E else forceBad E)).M.run
      (encodeTuple [[decide (p=cand)],good,bad])=PMF.pure (encodeTuple [good,bad,flag]) := by
    by_cases hcap : cap≤h.maxInput
    · simp only [hcap,if_true]
      simpa [flag,hcap] using branch_run E [decide (p=cand)] good bad room'
    · simpa [flag,hcap] using force_run E [decide (p=cand)] good bad room'
  apply pure_chain _ _ _ _ routeRun
  intro r
  rw [Cascade.PacketBranch.run_stage _ _ _ _ _ _ r]
  by_cases ok : p=cand ∧ cap≤h.maxInput
  · simp only [flag,if_pos ok,if_true]
    have well := (ThresholdVESSRejectLaw.well N d w b n p).mp ok.1
    have valid := (ThresholdVESSRejectLaw.width H g pk x B w b n p well).trans_le ok.2
    have gh := (field_len _ _ (List.Mem.head _)).trans r
    obtain ⟨ss,a,s,u,v,len,shape,peq⟩ := well
    have de : decodeTuple 2 p=[ss,encodeTuple [a,s,u,v]] := peq ▸ decodeTuple_encodeTuple [ss,_]
    have dr : decodeTuple 4 (encodeTuple [a,s,u,v])=[a,s,u,v] := decodeTuple_encodeTuple [a,s,u,v]
    simp only [good,f,ThresholdVESSFixedProof.field,raw,salt,de,dr,List.getD_cons_zero,List.getD_cons_succ] at gh ⊢
    simp only [ThresholdVESSPublicVerify.address,de,List.getD_cons_zero,List.getD_cons_succ,ThresholdVESSProgrammedProof.head,dr] at hx valid
    conv_rhs => rw [peq]
    exact ThresholdVESSHashVerifier.run H g pk x B w b n _ m t h hw hn hb bits wide st sized a s u v ss len shape hm ht he hx valid gh
  · simp only [flag,if_neg ok,List.cons_ne_nil,if_false]
    rw [ThresholdVESSRejectLaw.reject H g pk x B w b n h p st (fun z => ok ⟨(ThresholdVESSRejectLaw.well ..).mpr z.1,z.2⟩),PMF.map_comp]
    exact fail_run h _ m t st addr hm he hx ht ((field_len [good,bad,flag] bad (by simp)).trans r)
end Foundations.ThresholdVESSTotalVerifier
