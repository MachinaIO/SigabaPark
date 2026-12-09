import Definitions.Def_Foundations_SealedTagTrialUpdate
import Definitions.Def_Foundations_SealedTagTrialRequest

/-! Process an external signing reply, preserving the old journal upon denial. -/
set_option maxRecDepth 4096
namespace Foundations.SealedTagTrialReply
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM EtMR
open SealedTagOneSignature (History W record wire)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
def zeroTag (t : ℕ) := List.replicate t false
def selectTag (t : ℕ) : Prog 42 := .ifBit 3 (nop 1) (putW 1 (zeroTag t))
def body (B t : ℕ) : Prog 42 := selectTag t ⨾ .prim (.copy 6 5) ⨾ rdL 6 39 (B+1) [7,8,9] ⨾
  frmL 10 B [2,1] ⨾ frmL 11 (4*B+2) [10,3,7,8,9] ⨾ frmL 41 (32*B+16) [11,4,5]
noncomputable def prepare (B t : ℕ) := parseM [1,2,3,4,5] (body B t) (B+2) (12*B+12)
theorem shape (B t : ℕ) : (body B t).LoopFree ∧ (body B t).CoinFree := by
  refine ⟨⟨⟨trivial,loopFree_putW ..⟩,trivial,lf_rdL ..,lf_frmL ..,lf_frmL ..,lf_frmL ..⟩,?_⟩
  simp only [body,selectTag,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨⟨rfl,coinFree_putW ..⟩,trivial,cf_rdL ..,cf_frmL ..,cf_frmL ..,cf_frmL ..⟩
def arg (msg tag : W) (keep : Bool) (rs : History) := encodeTuple [encodeTuple [msg,tag],[keep],tally rs,packed rs,publicLog rs]
theorem prepared (B t : ℕ) (msg reply : W) (keep : Bool) (admit : W) (rs : History)
    (hm : msg.length≤B) (hr : reply.length≤B) (ht : t≤B) (ha : admit.length≤B) (hs : (state rs).length≤B) :
    (prepare B t).run (encodeTuple [reply,msg,[keep],admit,state rs])=
      PMF.pure (encodeTuple [arg msg (if keep then reply else zeroTag t) keep rs,admit,state rs]) := by
  have sizes : (tally rs).length≤B ∧ (packed rs).length≤B ∧ (publicLog rs).length≤B ∧ 1≤B := by
    simp only [state,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at hs
    omega
  let s := ld ([1,2,3,4,5]:List (Fin 42)) [reply,msg,[keep],admit,state rs]
  let tag := if keep then reply else zeroTag t
  have bt : tag.length≤B := by cases keep <;> simp [tag,zeroTag,hr,ht]
  have sel : (selectTag t).run s=Function.update s 1 tag := by
    cases keep <;> simp [selectTag,run_ifBit,run_nop,run_putW,s,ld,updApp,hd,tag,Function.update_idem]
  rw [prepare,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl (by simp;omega)
    (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  change (body B t).run s 41=_
  rw [body,run_seq,sel,run_seq,run_prim,run_seq,run_rdL (by decide : (6:Fin 42)≠39) _ [7,8,9]
    [tally rs,packed rs,publicLog rs] [] _ rfl (by decide) (by decide) (by simp;omega)
    (by simp [s,ld,updApp,state,Prim.apply]) (by rfl),run_seq,
    run_frmL_full 10 B [2,1] _ (by decide) (by decide) (by simp [s,ld,updApp,Prim.apply,bt,hm]),run_seq,
    run_frmL_full 11 (4*B+2) [10,3,7,8,9] _ (by decide) (by decide) (by
      simp [s,ld,updApp,Prim.apply,clrL,GGM.length_encodeTuple'];omega),
    run_frmL_full 41 (32*B+16) [11,4,5] _ (by decide) (by decide) (by
      simp [s,ld,updApp,Prim.apply,clrL,GGM.length_encodeTuple'];omega)]
  simp [s,ld,updApp,Prim.apply,clrL,arg,tag]
def finish (N : ℕ) : Prog 42 := .ifBit 2 (.prim (.copy 41 1)) (frmL 41 N [4,3])
noncomputable def last (N : ℕ) := parseM [1,2,3] (finish N) (N+2) (8*N+8)
theorem lastShape (N : ℕ) : (finish N).LoopFree ∧ (finish N).CoinFree :=
  ⟨⟨trivial,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩⟩
theorem finished (N : ℕ) (result st : W) (yes : Bool) (hr : result.length≤N) (hs : st.length≤N) :
    (last N).run (encodeTuple [result,EtMM.flagW yes,st])=PMF.pure (if yes then result else encodeTuple [[],st]) := by
  have h : (EtMM.flagW yes).length≤1 := by cases yes <;> decide
  rw [last,run_parseM _ (by unfold Reserved;decide) _ (lastShape ..).1 (lastShape ..).2 _ _ _ rfl
    (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  cases yes
  · simp only [finish,run_ifBit,ld,updApp,EtMM.flagW,hd,ite_false,Bool.false_eq_true,decide_false]
    rw [run_frmL_full 41 N [4,3] _ (by decide) (by decide) (by simp [hs])]
    simp [clrL]
  · simp [finish,run_ifBit,ld,updApp,EtMM.flagW,hd,run_prim,Prim.apply]
noncomputable def machine (B v n t : ℕ) :=
  (prepare B t).andThenLin ((Carry.onFirst (SealedTagTrialUpdate.machine B v n) (256*(B+1))).andThenLin (last (256*(B+1))))
noncomputable def outcome (v n : ℕ) (keep yes : Bool) (msg tag : W) (rs : History) : PMF (W × History) :=
  if yes then (uniformWord v).bind fun iv => (uniformWord n).map fun pad =>
    let r := record keep msg tag iv pad
    (wire r,r::rs)
  else PMF.pure ([],rs)
theorem law (B v n t : ℕ) (keep yes : Bool) (msg reply : W) (rs : History) (hv : v≤B) (hn : n≤B)
    (hm : msg.length≤B) (hr : reply.length≤B) (ht : t≤B) (hs : (state rs).length≤B)
    (room : 4*v+4*(msg.length+max reply.length t)+2*n+5≤B) :
    let tag := if keep then reply else zeroTag t
    (machine B v n t).run (encodeTuple [reply,msg,[keep],EtMM.flagW yes,state rs])=
      (outcome v n keep yes msg tag rs).map fun z => encodeTuple [z.1,state z.2] := by
  intro tag
  have htag : tag.length≤ max reply.length t := by cases keep <;> simp [tag,zeroTag]
  have hf : (EtMM.flagW yes).length≤1 := by cases yes <;> decide
  have sizes : (tally rs).length≤B ∧ (packed rs).length≤B ∧ (publicLog rs).length≤B ∧ 1≤B := by
    simp only [state,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at hs
    omega
  have hlen : rs.length≤B := by simpa [tally] using sizes.1
  let a := arg msg tag keep rs
  let rest := encodeTuple [EtMM.flagW yes,state rs]
  have limit : (MultiTapeTM.frame a++rest).length≤256*(B+1) := by
    simp [a,rest,arg,GGM.length_encodeTuple',length_frame];omega
  have output (iv pad : W) (hi : iv.length=v) (hp : pad.length=n) :
      (encodeTuple [wire (record keep msg tag iv pad),state (record keep msg tag iv pad::rs)]).length≤256*(B+1) := by
    cases keep <;> simp [state,publicLog,packed,tally,SealedTagRecordTape.privateWord,wire,record,
      encodeTuple_cons,encodeTuple_nil,length_frame,hi,hp,OTP.length_xorWord] at sizes ⊢ <;> omega
  rw [machine,Machine.run_andThenLin,prepared B t msg reply keep _ rs hm hr ht (by omega) hs,PMF.pure_bind,
    Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ a rest limit]
  dsimp only [a,arg]
  rw [SealedTagTrialUpdate.update B v n keep msg tag rs
      (by omega) hv hn hlen sizes.2.1 sizes.2.2.1 (by omega),PMF.bind_map,PMF.bind_bind]
  let ret := fun (iv pad : W) => let r := record keep msg tag iv pad
    if yes then encodeTuple [wire r,state (r::rs)] else encodeTuple [[],state rs]
  have eval : ((uniformWord v).bind fun iv => (uniformWord n).map (ret iv)) =
      (outcome v n keep yes msg tag rs).map (fun z => encodeTuple [z.1,state z.2]) := by
    cases yes <;> simp [outcome,ret,PMF.map_bind,PMF.map_comp,Function.comp_def]
    rw [←PMF.bind_pure_comp];exact PMF.bind_const _ _
  apply Eq.trans _ eval
  apply Probability.PMF.bind_congr_on_support
  intro iv hi
  have hi := BitString.length_of_mem_support_uniformList hi
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro pad hp
  have hp := BitString.length_of_mem_support_uniformList hp
  let r := record keep msg tag iv pad
  change (last _).run (encodeTuple [encodeTuple [wire r,state (r::rs)],EtMM.flagW yes,state rs])=PMF.pure (ret iv pad)
  exact finished _ _ _ yes (output iv pad hi hp) (by omega)
end Foundations.SealedTagTrialReply
