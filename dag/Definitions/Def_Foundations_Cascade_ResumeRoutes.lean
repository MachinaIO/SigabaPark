import Definitions.Def_Foundations_Cascade_PacketChain
import Definitions.Def_Foundations_Cascade_ChildPacket

/-! # Register layouts for the cascade resumption stages

The routing programs rearrange parsed fields, keeping node tags and reply
words distinct even when the public key length is zero.
-/
namespace Foundations.Cascade.ResumeRoutes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP PacketRoute Yao.PrepWriter
abbrev Word := List Bool

def cellSplitW (N : ℕ) := (cat (framed (field N 1)) (cat (framed (field N 2)) (cat (field N 3) (tuple [(field N 4)]))))

noncomputable def cellSplit (N : ℕ) := route N [1,2,3,4] (cellSplitW N)

theorem cellSplit_run (N : ℕ) (x suffix cell reply : Word) (hi : (encodeTuple [x,suffix,cell,reply]).length≤N) :
    (cellSplit N).M.run (encodeTuple [x,suffix,cell,reply]) = PMF.pure ((MultiTapeTM.frame x) ++ ((MultiTapeTM.frame suffix) ++ (cell ++ (encodeTuple [reply])))) := by
  rw [cellSplit,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[x,suffix,cell,reply]) := (field_len _ _ hv).trans hi
  have h_x := h x (by simp)
  have h_suffix := h suffix (by simp)
  have h_cell := h cell (by simp)
  have h_reply := h reply (by simp)
  simp (config:={decide:=true}) [cellSplitW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_x,List.take_of_length_le h_suffix,List.take_of_length_le h_cell,List.take_of_length_le h_reply]

def cellBranchW (N : ℕ) := (tuple [(blank 4 (tuple [(field N 5),(field N 2),(field N 3),(field N 4)]) (tuple [(slice 4 1 N),(cat (framed (field N 1)) (field N 2)),(field N 3),(field N 4)])),(tuple [(tuple [(field N 1),(field N 4)]),(field N 2)]),(test 3 0 (lit [true]) (lit []))])

noncomputable def cellBranch (N : ℕ) := route N [1,2,3,4,5] (cellBranchW N)

theorem cellBranch_run (N : ℕ) (x suffix tag data reply : Word) (hi : (encodeTuple [x,suffix,tag,data,reply]).length≤N) :
    (cellBranch N).M.run (encodeTuple [x,suffix,tag,data,reply]) = PMF.pure (encodeTuple [(if data=[] then (encodeTuple [reply,suffix,tag,data]) else (encodeTuple [data.tail,((MultiTapeTM.frame x) ++ suffix),tag,data])),(encodeTuple [(encodeTuple [x,data]),suffix]),(if hd tag then [true] else [])]) := by
  rw [cellBranch,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[x,suffix,tag,data,reply]) := (field_len _ _ hv).trans hi
  have h_x := h x (by simp)
  have h_suffix := h suffix (by simp)
  have h_tag := h tag (by simp)
  have h_data := h data (by simp)
  have h_reply := h reply (by simp)
  simp (config:={decide:=true}) [cellBranchW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_x,List.take_of_length_le h_suffix,List.take_of_length_le h_tag,List.take_of_length_le h_data,List.take_of_length_le h_reply]
  all_goals simp [List.take_of_length_le (show data.tail.length≤N by simp only [List.length_tail];omega)]

def childJoinW (N : ℕ) := (cat (field N 1) (tuple [(field N 2)]))

noncomputable def childJoin (N : ℕ) := route N [1,2] (childJoinW N)

theorem childJoin_run (N : ℕ) (result suffix : Word) (hi : (encodeTuple [result,suffix]).length≤N) :
    (childJoin N).M.run (encodeTuple [result,suffix]) = PMF.pure (result ++ (encodeTuple [suffix])) := by
  rw [childJoin,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[result,suffix]) := (field_len _ _ hv).trans hi
  have h_result := h result (by simp)
  have h_suffix := h suffix (by simp)
  simp (config:={decide:=true}) [childJoinW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_result,List.take_of_length_le h_suffix]

def childJobW (N : ℕ) := (tuple [(field N 1),(field N 3),(lit [true]),(field N 2)])

noncomputable def childJob (N : ℕ) := route N [1,2,3] (childJobW N)

theorem childJob_run (N : ℕ) (key tab suffix : Word) (hi : (encodeTuple [key,tab,suffix]).length≤N) :
    (childJob N).M.run (encodeTuple [key,tab,suffix]) = PMF.pure (encodeTuple [key,suffix,[true],tab]) := by
  rw [childJob,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[key,tab,suffix]) := (field_len _ _ hv).trans hi
  have h_key := h key (by simp)
  have h_tab := h tab (by simp)
  have h_suffix := h suffix (by simp)
  simp (config:={decide:=true}) [childJobW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_key,List.take_of_length_le h_tab,List.take_of_length_le h_suffix]

def keyJobW (N : ℕ) := (tuple [(tuple [(lit []),(field N 1),(field N 2)]),(field N 3),(field N 4)])

noncomputable def keyJob (N : ℕ) := route N [1,2,3,4] (keyJobW N)

theorem keyJob_run (N : ℕ) (key msg tag data : Word) (hi : (encodeTuple [key,msg,tag,data]).length≤N) :
    (keyJob N).M.run (encodeTuple [key,msg,tag,data]) = PMF.pure (encodeTuple [(encodeTuple [[],key,msg]),tag,data]) := by
  rw [keyJob,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[key,msg,tag,data]) := (field_len _ _ hv).trans hi
  have h_key := h key (by simp)
  have h_msg := h msg (by simp)
  have h_tag := h tag (by simp)
  have h_data := h data (by simp)
  simp (config:={decide:=true}) [keyJobW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_key,List.take_of_length_le h_msg,List.take_of_length_le h_tag,List.take_of_length_le h_data]

def doneCellW (N : ℕ) := (cat (field N 1) (tuple [(tuple [(field N 2),(field N 3)])]))

noncomputable def doneCell (N : ℕ) := route N [1,2,3] (doneCellW N)

theorem doneCell_run (N : ℕ) (answer tag data : Word) (hi : (encodeTuple [answer,tag,data]).length≤N) :
    (doneCell N).M.run (encodeTuple [answer,tag,data]) = PMF.pure (answer ++ (encodeTuple [(encodeTuple [tag,data])])) := by
  rw [doneCell,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[answer,tag,data]) := (field_len _ _ hv).trans hi
  have h_answer := h answer (by simp)
  have h_tag := h tag (by simp)
  have h_data := h data (by simp)
  simp (config:={decide:=true}) [doneCellW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_answer,List.take_of_length_le h_tag,List.take_of_length_le h_data]

def longPrepW (N : ℕ) := (tuple [(tuple [(field N 1),(field N 5),(field N 6)]),(field N 2),(field N 3),(field N 4),(field N 1),(field N 5)])

noncomputable def longPrep (N : ℕ) := route N [1,2,3,4,5,6] (longPrepW N)

theorem longPrep_run (N : ℕ) (node x suffix reply ns ordinal : Word) (hi : (encodeTuple [node,x,suffix,reply,ns,ordinal]).length≤N) :
    (longPrep N).M.run (encodeTuple [node,x,suffix,reply,ns,ordinal]) = PMF.pure (encodeTuple [(encodeTuple [node,ns,ordinal]),x,suffix,reply,node,ns]) := by
  rw [longPrep,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[node,x,suffix,reply,ns,ordinal]) := (field_len _ _ hv).trans hi
  have h_node := h node (by simp)
  have h_x := h x (by simp)
  have h_suffix := h suffix (by simp)
  have h_reply := h reply (by simp)
  have h_ns := h ns (by simp)
  have h_ordinal := h ordinal (by simp)
  simp (config:={decide:=true}) [longPrepW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_node,List.take_of_length_le h_x,List.take_of_length_le h_suffix,List.take_of_length_le h_reply,List.take_of_length_le h_ns,List.take_of_length_le h_ordinal]

def longEvalW (N : ℕ) := (tuple [(tuple [(field N 2),(field N 3),(field N 1),(field N 4)]),(field N 5),(field N 6)])

noncomputable def longEval (N : ℕ) := route N [1,2,3,4,5,6] (longEvalW N)

theorem longEval_run (N : ℕ) (cell x suffix reply node ns : Word) (hi : (encodeTuple [cell,x,suffix,reply,node,ns]).length≤N) :
    (longEval N).M.run (encodeTuple [cell,x,suffix,reply,node,ns]) = PMF.pure (encodeTuple [(encodeTuple [x,suffix,cell,reply]),node,ns]) := by
  rw [longEval,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[cell,x,suffix,reply,node,ns]) := (field_len _ _ hv).trans hi
  have h_cell := h cell (by simp)
  have h_x := h x (by simp)
  have h_suffix := h suffix (by simp)
  have h_reply := h reply (by simp)
  have h_node := h node (by simp)
  have h_ns := h ns (by simp)
  simp (config:={decide:=true}) [longEvalW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_cell,List.take_of_length_le h_x,List.take_of_length_le h_suffix,List.take_of_length_le h_reply,List.take_of_length_le h_node,List.take_of_length_le h_ns]

def longWriteW (N : ℕ) := (cat (field N 1) (tuple [(field N 2),(field N 3)]))

noncomputable def longWrite (N : ℕ) := route N [1,2,3] (longWriteW N)

theorem longWrite_run (N : ℕ) (result node ns : Word) (hi : (encodeTuple [result,node,ns]).length≤N) :
    (longWrite N).M.run (encodeTuple [result,node,ns]) = PMF.pure (result ++ (encodeTuple [node,ns])) := by
  rw [longWrite,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[result,node,ns]) := (field_len _ _ hv).trans hi
  have h_result := h result (by simp)
  have h_node := h node (by simp)
  have h_ns := h ns (by simp)
  simp (config:={decide:=true}) [longWriteW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_result,List.take_of_length_le h_node,List.take_of_length_le h_ns]

def nodePartsW (N : ℕ) := (cat (field N 2) (tuple [(field N 1),(field N 3),(field N 4)]))

noncomputable def nodeParts (N : ℕ) := route N [1,2,3,4] (nodePartsW N)

theorem nodeParts_run (N : ℕ) (answer cell node ns : Word) (hi : (encodeTuple [answer,cell,node,ns]).length≤N) :
    (nodeParts N).M.run (encodeTuple [answer,cell,node,ns]) = PMF.pure (cell ++ (encodeTuple [answer,node,ns])) := by
  rw [nodeParts,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[answer,cell,node,ns]) := (field_len _ _ hv).trans hi
  have h_answer := h answer (by simp)
  have h_cell := h cell (by simp)
  have h_node := h node (by simp)
  have h_ns := h ns (by simp)
  simp (config:={decide:=true}) [nodePartsW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_answer,List.take_of_length_le h_cell,List.take_of_length_le h_node,List.take_of_length_le h_ns]

def nodePutW (N : ℕ) := (tuple [(tuple [(field N 4),(tuple [(field N 4),(field N 1),(field N 2)]),(field N 5)]),(field N 3)])

noncomputable def nodePut (N : ℕ) := route N [1,2,3,4,5] (nodePutW N)

theorem nodePut_run (N : ℕ) (tag data answer node ns : Word) (hi : (encodeTuple [tag,data,answer,node,ns]).length≤N) :
    (nodePut N).M.run (encodeTuple [tag,data,answer,node,ns]) = PMF.pure (encodeTuple [(encodeTuple [node,(encodeTuple [node,tag,data]),ns]),answer]) := by
  rw [nodePut,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[tag,data,answer,node,ns]) := (field_len _ _ hv).trans hi
  have h_tag := h tag (by simp)
  have h_data := h data (by simp)
  have h_answer := h answer (by simp)
  have h_node := h node (by simp)
  have h_ns := h ns (by simp)
  simp (config:={decide:=true}) [nodePutW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_tag,List.take_of_length_le h_data,List.take_of_length_le h_answer,List.take_of_length_le h_node,List.take_of_length_le h_ns]

def nodeOutW (N : ℕ) := (tuple [(field N 2),(field N 1)])

noncomputable def nodeOut (N : ℕ) := route N [1,2] (nodeOutW N)

theorem nodeOut_run (N : ℕ) (ns answer : Word) (hi : (encodeTuple [ns,answer]).length≤N) :
    (nodeOut N).M.run (encodeTuple [ns,answer]) = PMF.pure (encodeTuple [answer,ns]) := by
  rw [nodeOut,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[ns,answer]) := (field_len _ _ hv).trans hi
  have h_ns := h ns (by simp)
  have h_answer := h answer (by simp)
  simp (config:={decide:=true}) [nodeOutW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_ns,List.take_of_length_le h_answer]

def expandSplitW (N : ℕ) := (cat (field N 1) (tuple [(field N 2),(field N 3),(field N 4)]))

noncomputable def expandSplit (N : ℕ) := route N [1,2,3,4] (expandSplitW N)

theorem expandSplit_run (N : ℕ) (split reply ns ordinal : Word) (hi : (encodeTuple [split,reply,ns,ordinal]).length≤N) :
    (expandSplit N).M.run (encodeTuple [split,reply,ns,ordinal]) = PMF.pure (split ++ (encodeTuple [reply,ns,ordinal])) := by
  rw [expandSplit,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[split,reply,ns,ordinal]) := (field_len _ _ hv).trans hi
  have h_split := h split (by simp)
  have h_reply := h reply (by simp)
  have h_ns := h ns (by simp)
  have h_ordinal := h ordinal (by simp)
  simp (config:={decide:=true}) [expandSplitW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_split,List.take_of_length_le h_reply,List.take_of_length_le h_ns,List.take_of_length_le h_ordinal]

def depthArgsW (N : ℕ) := (tuple [(tuple [(field N 6)]),(tuple [(field N 2),(field N 3),(field N 4),(field N 5),(field N 6),(field N 7)]),(field N 1)])

noncomputable def depthArgs (N : ℕ) := route N [1,2,3,4,5,6,7] (depthArgsW N)

theorem depthArgs_run (N : ℕ) (flag node x suffix reply ns ordinal : Word) (hi : (encodeTuple [flag,node,x,suffix,reply,ns,ordinal]).length≤N) :
    (depthArgs N).M.run (encodeTuple [flag,node,x,suffix,reply,ns,ordinal]) = PMF.pure (encodeTuple [(encodeTuple [ns]),(encodeTuple [node,x,suffix,reply,ns,ordinal]),flag]) := by
  rw [depthArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[flag,node,x,suffix,reply,ns,ordinal]) := (field_len _ _ hv).trans hi
  have h_flag := h flag (by simp)
  have h_node := h node (by simp)
  have h_x := h x (by simp)
  have h_suffix := h suffix (by simp)
  have h_reply := h reply (by simp)
  have h_ns := h ns (by simp)
  have h_ordinal := h ordinal (by simp)
  simp (config:={decide:=true}) [depthArgsW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_flag,List.take_of_length_le h_node,List.take_of_length_le h_x,List.take_of_length_le h_suffix,List.take_of_length_le h_reply,List.take_of_length_le h_ns,List.take_of_length_le h_ordinal]

def openPhaseW (N : ℕ) := (cat (framed (field N 1)) (field N 2))

noncomputable def openPhase (N : ℕ) := route N [1,2] (openPhaseW N)

theorem openPhase_run (N : ℕ) (q saved : Word) (hi : (encodeTuple [q,saved]).length≤N) :
    (openPhase N).M.run (encodeTuple [q,saved]) = PMF.pure ((MultiTapeTM.frame q) ++ saved) := by
  rw [openPhase,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[q,saved]) := (field_len _ _ hv).trans hi
  have h_q := h q (by simp)
  have h_saved := h saved (by simp)
  simp (config:={decide:=true}) [openPhaseW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_q,List.take_of_length_le h_saved]

def openHistoryW (N : ℕ) := (cat (framed (field N 1)) (cat (framed (field N 2)) (cat (framed (field N 3)) (cat (framed (field N 4)) (cat (framed (field N 6)) (field N 5))))))

noncomputable def openHistory (N : ℕ) := route N [1,2,3,4,5,6] (openHistoryW N)

theorem openHistory_run (N : ℕ) (q reply level ordinal hist ns : Word) (hi : (encodeTuple [q,reply,level,ordinal,hist,ns]).length≤N) :
    (openHistory N).M.run (encodeTuple [q,reply,level,ordinal,hist,ns]) = PMF.pure ((MultiTapeTM.frame q) ++ ((MultiTapeTM.frame reply) ++ ((MultiTapeTM.frame level) ++ ((MultiTapeTM.frame ordinal) ++ ((MultiTapeTM.frame ns) ++ hist))))) := by
  rw [openHistory,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[q,reply,level,ordinal,hist,ns]) := (field_len _ _ hv).trans hi
  have h_q := h q (by simp)
  have h_reply := h reply (by simp)
  have h_level := h level (by simp)
  have h_ordinal := h ordinal (by simp)
  have h_hist := h hist (by simp)
  have h_ns := h ns (by simp)
  simp (config:={decide:=true}) [openHistoryW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_q,List.take_of_length_le h_reply,List.take_of_length_le h_level,List.take_of_length_le h_ordinal,List.take_of_length_le h_hist,List.take_of_length_le h_ns]

def gateArgsW (N : ℕ) := (tuple [(tuple [(field N 1),(field N 7)]),(field N 1),(field N 2),(field N 3),(field N 4),(field N 5),(field N 6),(field N 7),(field N 8)])

noncomputable def gateArgs (N : ℕ) := route N [1,2,3,4,5,6,7,8] (gateArgsW N)

theorem gateArgs_run (N : ℕ) (q reply level ordinal ns cache keys room : Word) (hi : (encodeTuple [q,reply,level,ordinal,ns,cache,keys,room]).length≤N) :
    (gateArgs N).M.run (encodeTuple [q,reply,level,ordinal,ns,cache,keys,room]) = PMF.pure (encodeTuple [(encodeTuple [q,keys]),q,reply,level,ordinal,ns,cache,keys,room]) := by
  rw [gateArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[q,reply,level,ordinal,ns,cache,keys,room]) := (field_len _ _ hv).trans hi
  have h_q := h q (by simp)
  have h_reply := h reply (by simp)
  have h_level := h level (by simp)
  have h_ordinal := h ordinal (by simp)
  have h_ns := h ns (by simp)
  have h_cache := h cache (by simp)
  have h_keys := h keys (by simp)
  have h_room := h room (by simp)
  simp (config:={decide:=true}) [gateArgsW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_q,List.take_of_length_le h_reply,List.take_of_length_le h_level,List.take_of_length_le h_ordinal,List.take_of_length_le h_ns,List.take_of_length_le h_cache,List.take_of_length_le h_keys,List.take_of_length_le h_room]

def lookupArgsW (N : ℕ) := (tuple [(tuple [(field N 2),(field N 7)]),(field N 1),(field N 2),(field N 3),(field N 4),(field N 5),(field N 6),(field N 7),(field N 8),(field N 9)])

noncomputable def lookupArgs (N : ℕ) := route N [1,2,3,4,5,6,7,8,9] (lookupArgsW N)

theorem lookupArgs_run (N : ℕ) (reject q reply level ordinal ns cache keys room : Word) (hi : (encodeTuple [reject,q,reply,level,ordinal,ns,cache,keys,room]).length≤N) :
    (lookupArgs N).M.run (encodeTuple [reject,q,reply,level,ordinal,ns,cache,keys,room]) = PMF.pure (encodeTuple [(encodeTuple [q,cache]),reject,q,reply,level,ordinal,ns,cache,keys,room]) := by
  rw [lookupArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[reject,q,reply,level,ordinal,ns,cache,keys,room]) := (field_len _ _ hv).trans hi
  have h_reject := h reject (by simp)
  have h_q := h q (by simp)
  have h_reply := h reply (by simp)
  have h_level := h level (by simp)
  have h_ordinal := h ordinal (by simp)
  have h_ns := h ns (by simp)
  have h_cache := h cache (by simp)
  have h_keys := h keys (by simp)
  have h_room := h room (by simp)
  simp (config:={decide:=true}) [lookupArgsW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_reject,List.take_of_length_le h_q,List.take_of_length_le h_reply,List.take_of_length_le h_level,List.take_of_length_le h_ordinal,List.take_of_length_le h_ns,List.take_of_length_le h_cache,List.take_of_length_le h_keys,List.take_of_length_le h_room]

def expandLookupW (N : ℕ) := (cat (field N 1) (tuple [(field N 2),(field N 3),(field N 4),(field N 5),(field N 6),(field N 7),(field N 8),(field N 9),(field N 10)]))

noncomputable def expandLookup (N : ℕ) := route N [1,2,3,4,5,6,7,8,9,10] (expandLookupW N)

theorem expandLookup_run (N : ℕ) (hit reject q reply level ordinal ns cache keys room : Word) (hi : (encodeTuple [hit,reject,q,reply,level,ordinal,ns,cache,keys,room]).length≤N) :
    (expandLookup N).M.run (encodeTuple [hit,reject,q,reply,level,ordinal,ns,cache,keys,room]) = PMF.pure (hit ++ (encodeTuple [reject,q,reply,level,ordinal,ns,cache,keys,room])) := by
  rw [expandLookup,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[hit,reject,q,reply,level,ordinal,ns,cache,keys,room]) := (field_len _ _ hv).trans hi
  have h_hit := h hit (by simp)
  have h_reject := h reject (by simp)
  have h_q := h q (by simp)
  have h_reply := h reply (by simp)
  have h_level := h level (by simp)
  have h_ordinal := h ordinal (by simp)
  have h_ns := h ns (by simp)
  have h_cache := h cache (by simp)
  have h_keys := h keys (by simp)
  have h_room := h room (by simp)
  simp (config:={decide:=true}) [expandLookupW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_hit,List.take_of_length_le h_reject,List.take_of_length_le h_q,List.take_of_length_le h_reply,List.take_of_length_le h_level,List.take_of_length_le h_ordinal,List.take_of_length_le h_ns,List.take_of_length_le h_cache,List.take_of_length_le h_keys,List.take_of_length_le h_room]

def guardW (N : ℕ) := (tuple [(tuple [(blank 4 (blank 12 (lit []) (blank 1 (lit []) (field N 3))) (lit [])),(tuple [(field N 7),(field N 8),(tuple [(field N 10),(field N 11),(field N 12)]),(field N 9)])]),(tuple [(field N 5),(field N 6),(field N 7),(field N 8),(field N 9),(field N 10),(field N 11),(field N 12)]),(blank 4 (blank 12 (lit []) (blank 1 (lit [true]) (lit []))) (lit []))])

noncomputable def guard (N : ℕ) := route N [1,2,3,4,5,6,7,8,9,10,11,12] (guardW N)

theorem guard_run (N : ℕ) (seen tag answer reject q reply level ordinal ns cache keys room : Word) (hi : (encodeTuple [seen,tag,answer,reject,q,reply,level,ordinal,ns,cache,keys,room]).length≤N) :
    (guard N).M.run (encodeTuple [seen,tag,answer,reject,q,reply,level,ordinal,ns,cache,keys,room]) = PMF.pure (encodeTuple [(encodeTuple [(if reject=[] then (if room=[] then [] else (if seen=[] then [] else answer)) else []),(encodeTuple [level,ordinal,(encodeTuple [cache,keys,room]),ns])]),(encodeTuple [q,reply,level,ordinal,ns,cache,keys,room]),(if reject=[] then (if room=[] then [] else (if seen=[] then [true] else [])) else [])]) := by
  rw [guard,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[seen,tag,answer,reject,q,reply,level,ordinal,ns,cache,keys,room]) := (field_len _ _ hv).trans hi
  have h_seen := h seen (by simp)
  have h_tag := h tag (by simp)
  have h_answer := h answer (by simp)
  have h_reject := h reject (by simp)
  have h_q := h q (by simp)
  have h_reply := h reply (by simp)
  have h_level := h level (by simp)
  have h_ordinal := h ordinal (by simp)
  have h_ns := h ns (by simp)
  have h_cache := h cache (by simp)
  have h_keys := h keys (by simp)
  have h_room := h room (by simp)
  simp (config:={decide:=true}) [guardW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_seen,List.take_of_length_le h_tag,List.take_of_length_le h_answer,List.take_of_length_le h_reject,List.take_of_length_le h_q,List.take_of_length_le h_reply,List.take_of_length_le h_level,List.take_of_length_le h_ordinal,List.take_of_length_le h_ns,List.take_of_length_le h_cache,List.take_of_length_le h_keys,List.take_of_length_le h_room]

def splitArgsW (N : ℕ) := (tuple [(tuple [(field N 1),(field N 3)]),(field N 2),(field N 5),(field N 4),(field N 1),(field N 3),(field N 6),(field N 7),(field N 8)])

noncomputable def splitArgs (N : ℕ) := route N [1,2,3,4,5,6,7,8] (splitArgsW N)

theorem splitArgs_run (N : ℕ) (q reply level ordinal ns cache keys room : Word) (hi : (encodeTuple [q,reply,level,ordinal,ns,cache,keys,room]).length≤N) :
    (splitArgs N).M.run (encodeTuple [q,reply,level,ordinal,ns,cache,keys,room]) = PMF.pure (encodeTuple [(encodeTuple [q,level]),reply,ns,ordinal,q,level,cache,keys,room]) := by
  rw [splitArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[q,reply,level,ordinal,ns,cache,keys,room]) := (field_len _ _ hv).trans hi
  have h_q := h q (by simp)
  have h_reply := h reply (by simp)
  have h_level := h level (by simp)
  have h_ordinal := h ordinal (by simp)
  have h_ns := h ns (by simp)
  have h_cache := h cache (by simp)
  have h_keys := h keys (by simp)
  have h_room := h room (by simp)
  simp (config:={decide:=true}) [splitArgsW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_q,List.take_of_length_le h_reply,List.take_of_length_le h_level,List.take_of_length_le h_ordinal,List.take_of_length_le h_ns,List.take_of_length_le h_cache,List.take_of_length_le h_keys,List.take_of_length_le h_room]

def dispatchArgsW (N : ℕ) := (tuple [(tuple [(field N 1),(field N 2),(field N 3),(field N 4)]),(field N 5),(field N 6),(field N 4),(field N 7),(field N 8),(field N 9)])

noncomputable def dispatchArgs (N : ℕ) := route N [1,2,3,4,5,6,7,8,9] (dispatchArgsW N)

theorem dispatchArgs_run (N : ℕ) (split reply ns ordinal q level cache keys room : Word) (hi : (encodeTuple [split,reply,ns,ordinal,q,level,cache,keys,room]).length≤N) :
    (dispatchArgs N).M.run (encodeTuple [split,reply,ns,ordinal,q,level,cache,keys,room]) = PMF.pure (encodeTuple [(encodeTuple [split,reply,ns,ordinal]),q,level,ordinal,cache,keys,room]) := by
  rw [dispatchArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[split,reply,ns,ordinal,q,level,cache,keys,room]) := (field_len _ _ hv).trans hi
  have h_split := h split (by simp)
  have h_reply := h reply (by simp)
  have h_ns := h ns (by simp)
  have h_ordinal := h ordinal (by simp)
  have h_q := h q (by simp)
  have h_level := h level (by simp)
  have h_cache := h cache (by simp)
  have h_keys := h keys (by simp)
  have h_room := h room (by simp)
  simp (config:={decide:=true}) [dispatchArgsW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_split,List.take_of_length_le h_reply,List.take_of_length_le h_ns,List.take_of_length_le h_ordinal,List.take_of_length_le h_q,List.take_of_length_le h_level,List.take_of_length_le h_cache,List.take_of_length_le h_keys,List.take_of_length_le h_room]

def writeHistoryW (N : ℕ) := (cat (field N 1) (tuple [(field N 2),(field N 3),(field N 4),(field N 5),(field N 6),(field N 7)]))

noncomputable def writeHistory (N : ℕ) := route N [1,2,3,4,5,6,7] (writeHistoryW N)

theorem writeHistory_run (N : ℕ) (result q level ordinal cache keys room : Word) (hi : (encodeTuple [result,q,level,ordinal,cache,keys,room]).length≤N) :
    (writeHistory N).M.run (encodeTuple [result,q,level,ordinal,cache,keys,room]) = PMF.pure (result ++ (encodeTuple [q,level,ordinal,cache,keys,room])) := by
  rw [writeHistory,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[result,q,level,ordinal,cache,keys,room]) := (field_len _ _ hv).trans hi
  have h_result := h result (by simp)
  have h_q := h q (by simp)
  have h_level := h level (by simp)
  have h_ordinal := h ordinal (by simp)
  have h_cache := h cache (by simp)
  have h_keys := h keys (by simp)
  have h_room := h room (by simp)
  simp (config:={decide:=true}) [writeHistoryW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_result,List.take_of_length_le h_q,List.take_of_length_le h_level,List.take_of_length_le h_ordinal,List.take_of_length_le h_cache,List.take_of_length_le h_keys,List.take_of_length_le h_room]

def saveW (N : ℕ) := (tuple [(field N 1),(tuple [(field N 4),(field N 5),(tuple [(cat (field N 6) (framed (tuple [(field N 3),(lit [false]),(field N 1)]))),(cat (field N 7) (framed (field N 3))),(slice 8 1 N)]),(field N 2)])])

noncomputable def save (N : ℕ) := route N [1,2,3,4,5,6,7,8] (saveW N)

theorem save_run (N : ℕ) (answer ns q level ordinal cache keys data : Word) (hi : (encodeTuple [answer,ns,q,level,ordinal,cache,keys,data]).length≤N) :
    (save N).M.run (encodeTuple [answer,ns,q,level,ordinal,cache,keys,data]) = PMF.pure (encodeTuple [answer,(encodeTuple [level,ordinal,(encodeTuple [(cache ++ (MultiTapeTM.frame (encodeTuple [q,[false],answer]))),(keys ++ (MultiTapeTM.frame q)),data.tail]),ns])]) := by
  rw [save,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[answer,ns,q,level,ordinal,cache,keys,data]) := (field_len _ _ hv).trans hi
  have h_answer := h answer (by simp)
  have h_ns := h ns (by simp)
  have h_q := h q (by simp)
  have h_level := h level (by simp)
  have h_ordinal := h ordinal (by simp)
  have h_cache := h cache (by simp)
  have h_keys := h keys (by simp)
  have h_data := h data (by simp)
  simp (config:={decide:=true}) [saveW,value_tuple,blank,test,field,slice,env,port,ld,updApp,Function.update_apply,cat,framed,lit,List.drop_one,List.take_of_length_le h_answer,List.take_of_length_le h_ns,List.take_of_length_le h_q,List.take_of_length_le h_level,List.take_of_length_le h_ordinal,List.take_of_length_le h_cache,List.take_of_length_le h_keys,List.take_of_length_le h_data]
  all_goals simp [List.take_of_length_le (show data.tail.length≤N by simp only [List.length_tail];omega)]

end Foundations.Cascade.ResumeRoutes
