import Definitions.Def_Foundations_OPRFOneMoreRequestGate

/-! # Private-state layout for the one-more driver
The five fields carry the first table, next ordinal, unused bank, second
table and output journal. Every completed operation returns reply and state. -/
namespace Foundations.OPRFOneMoreDriverLayout
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter

def secondInputW (B : ℕ) := let f:=field B; cat (framed (f 1)) (cat (framed (f 2)) (f 3))
noncomputable def secondInput (B : ℕ) := route B [1,2,3] (secondInputW B)
theorem secondInput_run (B : ℕ) (x g st : ROM.Word) (h : (encodeTuple [x,g,st]).length≤B) :
    (secondInput B).M.run (encodeTuple [x,g,st])=PMF.pure (MultiTapeTM.frame x ++ (MultiTapeTM.frame g ++ st)) := by
  rw [secondInput,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[x,g,st]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [secondInputW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l x (by simp)),List.take_of_length_le (l g (by simp)),List.take_of_length_le (l st (by simp))]

def secondArgsW (B : ℕ) := let f:=field B; tuple [tuple [f 1,f 3,f 4,f 5],f 1,f 2,f 6,f 7]
noncomputable def secondArgs (B : ℕ) := route B [1,2,3,4,5,6,7] (secondArgsW B)
theorem secondArgs_run (B : ℕ) (x g t i bank u j : ROM.Word) (h : (encodeTuple [x,g,t,i,bank,u,j]).length≤B) :
    (secondArgs B).M.run (encodeTuple [x,g,t,i,bank,u,j])=PMF.pure (encodeTuple [encodeTuple [x,t,i,bank],x,g,u,j]) := by
  rw [secondArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[x,g,t,i,bank,u,j]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [secondArgsW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l x (by simp)),List.take_of_length_le (l g (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l j (by simp))]

def unpackAW (B : ℕ) := let f:=field B; cat (f 1) (tuple [f 2,f 3,f 4])
noncomputable def unpackA (B : ℕ) := route B [1,2,3,4] (unpackAW B)
theorem unpackA_run (B : ℕ) (raw t i bank : ROM.Word) (h : (encodeTuple [raw,t,i,bank]).length≤B) :
    (unpackA B).M.run (encodeTuple [raw,t,i,bank])=PMF.pure (raw ++ encodeTuple [t,i,bank]) := by
  rw [unpackA,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[raw,t,i,bank]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [unpackAW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l raw (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp))]

def unpackBW (B : ℕ) := let f:=field B; cat (f 1) (tuple [f 2,f 3,f 4,f 5])
noncomputable def unpackB (B : ℕ) := route B [1,2,3,4,5] (unpackBW B)
theorem unpackB_run (B : ℕ) (raw j t i bank : ROM.Word) (h : (encodeTuple [raw,j,t,i,bank]).length≤B) :
    (unpackB B).M.run (encodeTuple [raw,j,t,i,bank])=PMF.pure (raw ++ encodeTuple [j,t,i,bank]) := by
  rw [unpackB,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[raw,j,t,i,bank]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [unpackBW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l raw (by simp)),List.take_of_length_le (l j (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp))]

def finishSecondW (B : ℕ) := let f:=field B; tuple [f 1,tuple [f 4,f 5,f 6,f 2,f 3]]
noncomputable def finishSecond (B : ℕ) := route B [1,2,3,4,5,6] (finishSecondW B)
theorem finishSecond_run (B : ℕ) (v u j t i bank : ROM.Word) (h : (encodeTuple [v,u,j,t,i,bank]).length≤B) :
    (finishSecond B).M.run (encodeTuple [v,u,j,t,i,bank])=PMF.pure (encodeTuple [v,encodeTuple [t,i,bank,u,j]]) := by
  rw [finishSecond,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[v,u,j,t,i,bank]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [finishSecondW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l v (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l j (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp))]

def firstInputW (B : ℕ) := let f:=field B; cat (framed (f 1)) (f 2)
noncomputable def firstInput (B : ℕ) := route B [1,2] (firstInputW B)
theorem firstInput_run (B : ℕ) (x st : ROM.Word) (h : (encodeTuple [x,st]).length≤B) :
    (firstInput B).M.run (encodeTuple [x,st])=PMF.pure (MultiTapeTM.frame x ++ st) := by
  rw [firstInput,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[x,st]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [firstInputW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l x (by simp)),List.take_of_length_le (l st (by simp))]

def firstArgsW (B : ℕ) := let f:=field B; tuple [tuple [f 1,f 2,f 3,f 4],f 5,f 6]
noncomputable def firstArgs (B : ℕ) := route B [1,2,3,4,5,6] (firstArgsW B)
theorem firstArgs_run (B : ℕ) (x t i bank u j : ROM.Word) (h : (encodeTuple [x,t,i,bank,u,j]).length≤B) :
    (firstArgs B).M.run (encodeTuple [x,t,i,bank,u,j])=PMF.pure (encodeTuple [encodeTuple [x,t,i,bank],u,j]) := by
  rw [firstArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[x,t,i,bank,u,j]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [firstArgsW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l x (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l j (by simp))]

def unpackCW (B : ℕ) := let f:=field B; cat (f 1) (tuple [f 2,f 3])
noncomputable def unpackC (B : ℕ) := route B [1,2,3] (unpackCW B)
theorem unpackC_run (B : ℕ) (raw u j : ROM.Word) (h : (encodeTuple [raw,u,j]).length≤B) :
    (unpackC B).M.run (encodeTuple [raw,u,j])=PMF.pure (raw ++ encodeTuple [u,j]) := by
  rw [unpackC,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[raw,u,j]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [unpackCW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l raw (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l j (by simp))]

def unpackDW (B : ℕ) := let f:=field B; cat (f 1) (tuple [f 2,f 3,f 4,f 5,f 6])
noncomputable def unpackD (B : ℕ) := route B [1,2,3,4,5,6] (unpackDW B)
theorem unpackD_run (B : ℕ) (cell t i bank u j : ROM.Word) (h : (encodeTuple [cell,t,i,bank,u,j]).length≤B) :
    (unpackD B).M.run (encodeTuple [cell,t,i,bank,u,j])=PMF.pure (cell ++ encodeTuple [t,i,bank,u,j]) := by
  rw [unpackD,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[cell,t,i,bank,u,j]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [unpackDW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l cell (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l j (by simp))]

def finishFirstW (B : ℕ) := let f:=field B; tuple [f 2,tuple [f 3,f 4,f 5,f 6,f 7]]
noncomputable def finishFirst (B : ℕ) := route B [1,2,3,4,5,6,7] (finishFirstW B)
theorem finishFirst_run (B : ℕ) (idx v t i bank u j : ROM.Word) (h : (encodeTuple [idx,v,t,i,bank,u,j]).length≤B) :
    (finishFirst B).M.run (encodeTuple [idx,v,t,i,bank,u,j])=PMF.pure (encodeTuple [v,encodeTuple [t,i,bank,u,j]]) := by
  rw [finishFirst,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[idx,v,t,i,bank,u,j]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [finishFirstW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l idx (by simp)),List.take_of_length_le (l v (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l j (by simp))]

def readJournalW (B : ℕ) := let f:=field B; tuple [f 5,tuple [f 1,f 2,f 3,f 4,f 5]]
noncomputable def readJournal (B : ℕ) := route B [1,2,3,4,5] (readJournalW B)
theorem readJournal_run (B : ℕ) (t i bank u j : ROM.Word) (h : (encodeTuple [t,i,bank,u,j]).length≤B) :
    (readJournal B).M.run (encodeTuple [t,i,bank,u,j])=PMF.pure (encodeTuple [j,encodeTuple [t,i,bank,u,j]]) := by
  rw [readJournal,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[t,i,bank,u,j]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [readJournalW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l j (by simp))]

end Foundations.OPRFOneMoreDriverLayout
