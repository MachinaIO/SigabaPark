import Definitions.Def_Foundations_ThresholdGSProgrammableDriver

/-! # Physical threshold GS setup, public-view access and challenger dispatch
The client obtains the public portion of the installed corrupt-share view.
The private programmable state is carried across all ordinary queries. -/
namespace Foundations.ThresholdGSProgrammablePorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter

def installedW (B : ℕ) := let f:=field B; tuple [lit [],tuple [f 1,f 2]]
noncomputable def installed (B : ℕ) := route B [1,2] (installedW B)
theorem installed_run (B : ℕ) (view st : ROM.Word) (h : (encodeTuple [view,st]).length≤B) :
    (installed B).M.run (encodeTuple [view,st])=PMF.pure (encodeTuple [[],encodeTuple [view,st]]) := by
  rw [installed,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[view,st]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [installedW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l view (by simp)),List.take_of_length_le (l st (by simp))]

def getInputW (B : ℕ) := let f:=field B; f 2
noncomputable def getInput (B : ℕ) := route B [1,2] (getInputW B)
theorem getInput_run (B : ℕ) (old x : ROM.Word) (h : (encodeTuple [old,x]).length≤B) :
    (getInput B).M.run (encodeTuple [old,x])=PMF.pure (x) := by
  rw [getInput,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[old,x]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [getInputW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l old (by simp)),List.take_of_length_le (l x (by simp))]

def openStateW (B : ℕ) := let f:=field B; cat (f 1) (framed (f 2))
noncomputable def openState (B : ℕ) := route B [1,2] (openStateW B)
theorem openState_run (B : ℕ) (st x : ROM.Word) (h : (encodeTuple [st,x]).length≤B) :
    (openState B).M.run (encodeTuple [st,x])=PMF.pure (st ++ MultiTapeTM.frame x) := by
  rw [openState,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[st,x]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [openStateW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l st (by simp)),List.take_of_length_le (l x (by simp))]

def viewOnlyW (B : ℕ) := let f:=field B; tuple [f 1,tuple [f 1,f 2]]
noncomputable def viewOnly (B : ℕ) := route B [1,2,3] (viewOnlyW B)
theorem viewOnly_run (B : ℕ) (view st req : ROM.Word) (h : (encodeTuple [view,st,req]).length≤B) :
    (viewOnly B).M.run (encodeTuple [view,st,req])=PMF.pure (encodeTuple [view,encodeTuple [view,st]]) := by
  rw [viewOnly,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[view,st,req]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [viewOnlyW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l view (by simp)),List.take_of_length_le (l st (by simp)),List.take_of_length_le (l req (by simp))]

def forwardW (B : ℕ) := let f:=field B; tuple [f 2,tuple [f 1]]
noncomputable def forward (B : ℕ) := route B [1,2] (forwardW B)
theorem forward_run (B : ℕ) (st req : ROM.Word) (h : (encodeTuple [st,req]).length≤B) :
    (forward B).M.run (encodeTuple [st,req])=PMF.pure (encodeTuple [req,encodeTuple [st]]) := by
  rw [forward,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[st,req]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [forwardW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l st (by simp)),List.take_of_length_le (l req (by simp))]

def simArgsW (B : ℕ) := let f:=field B; tuple [tuple [lit [],f 2,f 3],f 1]
noncomputable def simArgs (B : ℕ) := route B [1,2,3] (simArgsW B)
theorem simArgs_run (B : ℕ) (view st req : ROM.Word) (h : (encodeTuple [view,st,req]).length≤B) :
    (simArgs B).M.run (encodeTuple [view,st,req])=PMF.pure (encodeTuple [encodeTuple [[],st,req],view]) := by
  rw [simArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[view,st,req]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [simArgsW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l view (by simp)),List.take_of_length_le (l st (by simp)),List.take_of_length_le (l req (by simp))]

def unwrapW (B : ℕ) := let f:=field B; cat (f 1) (framed (f 2))
noncomputable def unwrap (B : ℕ) := route B [1,2] (unwrapW B)
theorem unwrap_run (B : ℕ) (result view : ROM.Word) (h : (encodeTuple [result,view]).length≤B) :
    (unwrap B).M.run (encodeTuple [result,view])=PMF.pure (result ++ MultiTapeTM.frame view) := by
  rw [unwrap,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[result,view]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [unwrapW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l result (by simp)),List.take_of_length_le (l view (by simp))]

def restoreW (B : ℕ) := let f:=field B; tuple [f 1,tuple [f 3,f 2]]
noncomputable def restore (B : ℕ) := route B [1,2,3] (restoreW B)
theorem restore_run (B : ℕ) (reply st view : ROM.Word) (h : (encodeTuple [reply,st,view]).length≤B) :
    (restore B).M.run (encodeTuple [reply,st,view])=PMF.pure (encodeTuple [reply,encodeTuple [view,st]]) := by
  rw [restore,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[reply,st,view]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [restoreW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l reply (by simp)),List.take_of_length_le (l st (by simp)),List.take_of_length_le (l view (by simp))]

noncomputable def fetch (B : ℕ) := chain (openState B) viewOnly
noncomputable def resumed (B : ℕ) := chain (unwrap B) restore
noncomputable def simulate (B : ℕ) (M : ℕ → ShamirRoot.Stage) :=
  chain (openState B) (fun c => carry (simArgs c) M resumed)

noncomputable def setup (B : ℕ) (I : Machine) :=
  chain (getInput B) (fun _ => chain (SigmaParallel.stage I) installed)

theorem fetch_run (B : ℕ) (v s q : ROM.Word)
    (fit : (encodeTuple [encodeTuple [v,s],q]).length ≤ B) :
    (fetch B).M.run (encodeTuple [encodeTuple [v,s],q])=PMF.pure (encodeTuple [v,encodeTuple [v,s]]) := by
  apply pure_chain _ _ _ _ (openState_run _ _ _ fit)
  intro cap
  have eq : encodeTuple [v,s] ++ MultiTapeTM.frame q = encodeTuple [v,s,q] := by
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eq] at cap ⊢
  exact viewOnly_run _ _ _ _ cap

theorem setup_run {α : Type} (B : ℕ) (I : Machine) (old x : ROM.Word) (μ : PMF α)
    (view state : α → ROM.Word) (fit : (encodeTuple [old,x]).length ≤ B)
    (sample : I.run x=μ.map (fun u => encodeTuple [view u,state u])) :
    (setup B I).M.run (encodeTuple [old,x])=μ.map (fun u => encodeTuple [[],encodeTuple [view u,state u]]) := by
  apply pure_chain _ _ _ _ (getInput_run _ _ _ fit)
  intro _
  rw [← PMF.bind_pure_comp]
  apply map_chain _ _ _ _ _ sample
  intro u _ cap
  exact installed_run _ _ _ cap

theorem simulate_run {α : Type} (B : ℕ) (M : ℕ → ShamirRoot.Stage)
    (view st q : ROM.Word) (μ : PMF α) (reply state : α → ROM.Word)
    (fit : (encodeTuple [encodeTuple [view,st],q]).length ≤ B)
    (step : ∀ c, (encodeTuple [[],st,q]).length ≤ c →
      (M c).M.run (encodeTuple [[],st,q])=μ.map (fun u => encodeTuple [reply u,state u])) :
    (simulate B M).M.run (encodeTuple [encodeTuple [view,st],q]) =
      μ.map (fun u => encodeTuple [reply u,encodeTuple [view,state u]]) := by
  apply pure_chain _ _ _ _ (openState_run _ _ _ fit)
  intro cap
  have e : encodeTuple [view,st] ++ MultiTapeTM.frame q = encodeTuple [view,st,q] := by
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at cap ⊢
  rw [← PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ _ (simArgs_run _ _ _ _ cap) _ _ (fun h => step _ ((field_len _ _ (List.Mem.head _)).trans h))
  intro u _ room
  apply pure_chain _ _ _ _ (unwrap_run _ _ _ room)
  intro room'
  have e : encodeTuple [reply u,state u] ++ MultiTapeTM.frame view=encodeTuple [reply u,state u,view] := by
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at room' ⊢
  exact restore_run _ _ _ _ room'

end Foundations.ThresholdGSProgrammablePorts
