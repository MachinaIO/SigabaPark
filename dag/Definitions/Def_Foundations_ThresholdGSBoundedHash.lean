import Definitions.Def_Foundations_ThresholdGSPublicHashMachine

/-! # Total public-hash simulator for threshold GS
The tape retains the public query in the log even on a domain violation.
For an oversized query it discards the tentative lookup result and restores
the original table. -/
namespace Foundations.ThresholdGSBoundedHash
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter ThresholdGSProofStore

def guardW (B cap : ℕ) :=
  let f := field B
  let st := tuple [f 3,f 4,f 5]
  tuple [tuple [f 1,st,f 2],slice 2 cap B,tuple [lit [],tuple [f 3,f 4,cat (framed (f 2)) (f 5)]]]

noncomputable def guardStage (B cap : ℕ) := route B [1,2,3,4,5] (guardW B cap)

theorem guard_run (B cap : ℕ) (pw x tbl sl pl : ROM.Word)
    (h : (encodeTuple [pw,x,tbl,sl,pl]).length≤B) :
    (guardStage B cap).M.run (encodeTuple [pw,x,tbl,sl,pl]) = PMF.pure
      (encodeTuple [encodeTuple [pw,encodeTuple [tbl,sl,pl],x],x.drop cap,
        encodeTuple [[],encodeTuple [tbl,sl,MultiTapeTM.frame x ++ pl]]]) := by
  rw [guardStage,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[pw,x,tbl,sl,pl]) := (field_len _ _ hv).trans h
  have tail : (x.drop cap).length≤B := by have := l x (by simp);simp;omega
  simp (config:={decide:=true}) [guardW,value_tuple,cat,lit,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le tail,List.take_of_length_le (l pw (by simp)),List.take_of_length_le (l x (by simp)),
    List.take_of_length_le (l tbl (by simp)),List.take_of_length_le (l sl (by simp)),List.take_of_length_le (l pl (by simp))]

noncomputable def selectM (B : ℕ) := route B [1,2,3] (blank 2 (field B 1) (field B 3))
theorem select_run (B : ℕ) (raw flag bad : ROM.Word) (h : (encodeTuple [raw,flag,bad]).length≤B) :
    (selectM B).M.run (encodeTuple [raw,flag,bad]) = PMF.pure (if flag=[] then raw else bad) := by
  rw [selectM,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[raw,flag,bad]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [blank,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l raw (by simp)),List.take_of_length_le (l bad (by simp))]

noncomputable def stage (h : ROM.Params) (B m n : ℕ) := chain (ThresholdGSShareProofRoutes.request B) (fun b =>
  carry (guardStage b h.maxInput) (fun c => ThresholdGSPublicHashMachine.stage c m n h.outLen) selectM)

theorem run (h : ROM.Params) (B m n : ℕ) (pw x : ROM.Word) (s : ROM.State)
    (hm : s.table.length≤m) (hl : h.outLen≤n) (hx : x.length≤n) (ht : (tableWord s.table).length≤n)
    (hi : (encodeTuple [pw,stateWord s,x]).length≤B) :
    (stage h B m n).M.run (encodeTuple [pw,stateWord s,x]) = (ROM.hash h true x s).map packed := by
  let un : ROM.Params := ⟨n,h.outLen⟩
  let bad := packed ([],record true s x)
  have eff : (ROM.hash h true x s).map packed = (ROM.hash un true x s).bind
      (fun r => PMF.pure (if x.drop h.maxInput=[] then packed r else bad)) := by
    by_cases v : x.length≤h.maxInput
    · have eq : x.drop h.maxInput=[] := List.drop_eq_nil_iff.mpr v
      have same : ROM.hash h true x s = ROM.hash un true x s := by simp [ROM.hash,un,v,hx]
      rw [same,← PMF.bind_pure_comp]
      simp only [eq,ite_true,Function.comp_def]
    · have eq : x.drop h.maxInput≠[] := fun a => v (List.drop_eq_nil_iff.mp a)
      simp [eq,ROM.hash,v,bad,PMF.bind_const]
  rw [eff]
  apply pure_chain _ _ _ _ (ThresholdGSShareProofRoutes.request_run _ _ _ _ hi)
  intro fit
  apply carry_run _ _ _ _ _ _ (guard_run _ _ pw x (tableWord s.table) (encodeTuple s.schemeLog) (encodeTuple s.publicLog) fit)
    (ROM.hash un true x s) packed _ _ _
  · intro room
    exact ThresholdGSPublicHashMachine.run un _ m n pw x s hx hm hl hx ht ((field_len _ _ (List.Mem.head _)).trans room)
  · intro r _ bound
    exact select_run _ _ _ _ bound

end Foundations.ThresholdGSBoundedHash
