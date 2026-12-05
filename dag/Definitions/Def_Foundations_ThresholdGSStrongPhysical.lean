import Definitions.Def_Foundations_ThresholdGSReportCapacity

/-! # Strong GS reducer with physical decryption and report dispatch
The ordinary decryption answer supplies the base for every equality-of-log
proof. Rejected answers preserve the programmable table. -/
namespace Foundations.ThresholdGSStrongPhysical
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter

def saveBaseW (B : ℕ) := let f:=field B; tuple [tuple [f 1,f 2],f 1]
noncomputable def saveBase (B : ℕ) := route B [1,2] (saveBaseW B)
theorem saveBase_run (B : ℕ) (reply store : ROM.Word) (h : (encodeTuple [reply,store]).length≤B) :
    (saveBase B).M.run (encodeTuple [reply,store])=PMF.pure (encodeTuple [encodeTuple [reply,store],reply]) := by
  rw [saveBase,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[reply,store]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [saveBaseW,ThresholdGSReportLoop.input,test,lit,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l reply (by simp)),List.take_of_length_le (l store (by simp))]

def recoverW (B : ℕ) := let f:=field B; cat (f 2) (f 1)
noncomputable def recover (B : ℕ) := route B [1,2] (recoverW B)
theorem recover_run (B : ℕ) (packed reply : ROM.Word) (h : (encodeTuple [packed,reply]).length≤B) :
    (recover B).M.run (encodeTuple [packed,reply])=PMF.pure (reply ++ packed) := by
  rw [recover,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[packed,reply]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [recoverW,ThresholdGSReportLoop.input,test,lit,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l packed (by simp)),List.take_of_length_le (l reply (by simp))]

def openStoreW (B : ℕ) := let f:=field B; cat (f 5) (tuple [f 1,f 2,f 4])
noncomputable def openStore (B : ℕ) := route B [1,2,3,4,5] (openStoreW B)
theorem openStore_run (B : ℕ) (flag base u vec store : ROM.Word) (h : (encodeTuple [flag,base,u,vec,store]).length≤B) :
    (openStore B).M.run (encodeTuple [flag,base,u,vec,store])=PMF.pure (store ++ encodeTuple [flag,base,vec]) := by
  rw [openStore,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[flag,base,u,vec,store]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [openStoreW,ThresholdGSReportLoop.input,test,lit,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l flag (by simp)),List.take_of_length_le (l base (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l vec (by simp)),List.take_of_length_le (l store (by simp))]

def viewFieldsW (B : ℕ) := let f:=field B; cat (f 1) (tuple [f 1,f 2,f 3,f 4,f 5])
noncomputable def viewFields (B : ℕ) := route B [1,2,3,4,5] (viewFieldsW B)
theorem viewFields_run (B : ℕ) (view st flag base vec : ROM.Word) (h : (encodeTuple [view,st,flag,base,vec]).length≤B) :
    (viewFields B).M.run (encodeTuple [view,st,flag,base,vec])=PMF.pure (view ++ encodeTuple [view,st,flag,base,vec]) := by
  rw [viewFields,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[view,st,flag,base,vec]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [viewFieldsW,ThresholdGSReportLoop.input,test,lit,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l view (by simp)),List.take_of_length_le (l st (by simp)),List.take_of_length_le (l flag (by simp)),List.take_of_length_le (l base (by simp)),List.take_of_length_le (l vec (by simp))]

def chooseArgsW (B : ℕ) := let f:=field B; tuple [tuple [lit [],tuple [f 4,f 5]],tuple [f 5,f 7,f 1,f 8,lit [],f 4],test 6 0 (lit [true]) (lit [])]
noncomputable def chooseArgs (B : ℕ) := route B [1,2,3,4,5,6,7,8] (chooseArgsW B)
theorem chooseArgs_run (B : ℕ) (keys corrupt pk view st flag base vec : ROM.Word) (h : (encodeTuple [keys,corrupt,pk,view,st,flag,base,vec]).length≤B) :
    (chooseArgs B).M.run (encodeTuple [keys,corrupt,pk,view,st,flag,base,vec])=PMF.pure (encodeTuple [encodeTuple [[],encodeTuple [view,st]],ThresholdGSReportLoop.input st base keys vec [] view,if hd flag then [true] else []]) := by
  rw [chooseArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[keys,corrupt,pk,view,st,flag,base,vec]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [chooseArgsW,ThresholdGSReportLoop.input,test,lit,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l keys (by simp)),List.take_of_length_le (l corrupt (by simp)),List.take_of_length_le (l pk (by simp)),List.take_of_length_le (l view (by simp)),List.take_of_length_le (l st (by simp)),List.take_of_length_le (l flag (by simp)),List.take_of_length_le (l base (by simp)),List.take_of_length_le (l vec (by simp))]

noncomputable def rows (M : Machine) (w B K cap : ℕ) :=
  chain (ThresholdGSReportLoop.prepare w cap) (fun _ => SigmaParallel.stage
    (ThresholdGSReportLoop.loop (OPRFOneMorePairResult.machine M) w B K))

noncomputable def selectRows (M : Machine) (w B K cap : ℕ) :=
  chain (chooseArgs cap) (fun c => Cascade.PacketBranch.stage c (SigmaParallel.stage (GGMHM.idM c)) (rows M w B K c))

noncomputable def restore (M : Machine) (w B K cap : ℕ) :=
  chain (recover cap) (fun c => chain (openStore c) (fun d => chain (viewFields d) (selectRows M w B K)))

noncomputable def decryption (M : Machine) (w B K cap : ℕ) (reconstruct : ℕ → ShamirRoot.Stage) :=
  carry (saveBase cap) reconstruct (restore M w B K)

open ThresholdGSReportExecution ThresholdGSReportLoop
theorem rowsLaw (M : Machine) (w B K cap : ℕ) (st base acc view : ROM.Word) (rs : List Row)
    (len : rs.length=K)
    (h : (input st base (frameRows rs).1 (frameRows rs).2 acc view).length ≤ cap)
    (fit : Fits M w B base view rs st acc) :
    (rows M w B K cap).M.run (input st base (frameRows rs).1 (frameRows rs).2 acc view)=fold M base view rs st acc := by
  apply pure_chain _ _ _ _ (prepare_run _ _ _ _ _ _ _ _ h)
  intro _
  subst K
  exact execution M w B base view st acc rs fit

def fields (keys corrupt pk st flag base vec : ROM.Word) :=
  [keys,corrupt,pk,encodeTuple [keys,corrupt,pk],st,flag,base,vec]

theorem selected (M : Machine) (w B K cap : ℕ) (keys corrupt pk st base vec : ROM.Word) (ok : Bool)
    (d : PMF ROM.Word)
    (h : (encodeTuple (fields keys corrupt pk st (encBit ok) base vec)).length ≤ cap)
    (success : ok=true → ∀ c,(input st base keys vec [] (encodeTuple [keys,corrupt,pk])).length ≤ c →
      (rows M w B K c).M.run (input st base keys vec [] (encodeTuple [keys,corrupt,pk]))=d) :
    (selectRows M w B K cap).M.run (encodeTuple (fields keys corrupt pk st (encBit ok) base vec)) =
      if ok then d else PMF.pure (encodeTuple [[],encodeTuple [encodeTuple [keys,corrupt,pk],st]]) := by
  let view := encodeTuple [keys,corrupt,pk]
  apply pure_chain _ _ _ _ (chooseArgs_run cap keys corrupt pk view st (encBit ok) base vec h)
  intro room
  rw [Cascade.PacketBranch.run_stage _ _ _ _ _ _ room]
  cases ok with
  | false =>
    simp only [encBit,hd,Bool.false_eq_true,ite_false,ite_true]
    exact GGMHM.run_idM _ _ ((field_len _ _ (List.Mem.head _)).trans room)
  | true =>
    simp only [encBit,hd,ite_true,List.cons_ne_nil,ite_false]
    let input := ThresholdGSReportLoop.input st base keys vec [] view
    have bound : input.length ≤ (chooseArgs cap).bound :=
      (field_len [encodeTuple [[],encodeTuple [view,st]],input,[true]] input (by simp)).trans room
    change (rows M w B K (chooseArgs cap).bound).M.run input=d
    exact success rfl _ bound

theorem restored (M : Machine) (w B K cap : ℕ) (keys corrupt pk st base vec aux : ROM.Word) (ok : Bool)
    (d : PMF ROM.Word)
    (h : (encodeTuple [encodeTuple [vec,encodeTuple [encodeTuple [keys,corrupt,pk],st]],encodeTuple [encBit ok,base,aux]]).length ≤ cap)
    (success : ok=true → ∀ c,(input st base keys vec [] (encodeTuple [keys,corrupt,pk])).length ≤ c →
      (rows M w B K c).M.run (input st base keys vec [] (encodeTuple [keys,corrupt,pk]))=d) :
    (restore M w B K cap).M.run (encodeTuple [encodeTuple [vec,encodeTuple [encodeTuple [keys,corrupt,pk],st]],encodeTuple [encBit ok,base,aux]]) =
      if ok then d else PMF.pure (encodeTuple [[],encodeTuple [encodeTuple [keys,corrupt,pk],st]]) := by
  let view := encodeTuple [keys,corrupt,pk]
  let store := encodeTuple [view,st]
  apply pure_chain _ _ _ _ (recover_run _ (encodeTuple [vec,store]) _ h)
  intro fit
  have e : encodeTuple [encBit ok,base,aux] ++ encodeTuple [vec,store] = encodeTuple [encBit ok,base,aux,vec,store] := by
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at fit ⊢
  apply pure_chain _ _ _ _ (openStore_run _ _ _ _ _ _ fit)
  intro fit
  have e : store ++ encodeTuple [encBit ok,base,vec]=encodeTuple [view,st,encBit ok,base,vec] := by
    simp [store,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at fit ⊢
  apply pure_chain _ _ _ _ (viewFields_run _ _ _ _ _ _ fit)
  intro fit
  have e : view ++ encodeTuple [view,st,encBit ok,base,vec]=encodeTuple (fields keys corrupt pk st (encBit ok) base vec) := by
    simp [fields,view,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at fit ⊢
  exact selected _ _ _ _ _ _ _ _ _ _ _ _ _ fit success

end Foundations.ThresholdGSStrongPhysical
