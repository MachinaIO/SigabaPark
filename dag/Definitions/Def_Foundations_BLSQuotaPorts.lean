import Definitions.Def_Foundations_BLSTableReplyCost
import Definitions.Def_Foundations_BLSAdmission

/-! # Native signing and hash ports with a persistent signing quota -/
namespace Foundations.BLSQuotaPorts
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSRecognition
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain ShamirRoot GGM GGMHM
abbrev W := List Bool
def state (pk u v tok tab : W) := encodeTuple [pk,u,v,tok,tab]
def admitted (q pk u v tok tab : W) := encodeTuple [q,pk,u,v,tok,tab]
def reject (st : W) := encodeTuple [[],st]
def request (q u v tab : W) := encodeTuple [encodeTuple [[],q,tab],u,v]
def remaining (hash : Bool) (tok : W) := if hash then tok else tok.drop 1
def allowed (hash : Bool) (tok ans : W) := if hash || !tok.isEmpty then ans else []

def openStateW (B : ℕ) := cat (tuple [field B 1]) (field B 2)
noncomputable def openState (B : ℕ) := route B [1,2] (openStateW B)

theorem openState_run (B : ℕ) (q st : W) (h : (encodeTuple [q,st]).length≤B) :
    (openState B).M.run (encodeTuple [q,st]) = PMF.pure (encodeTuple [q] ++ st) := by
  rw [openState,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[q,st]) := (field_len _ _ hw).trans h
  have hq := len q (by simp)
  have hst := len st (by simp)
  simp (config:={decide:=true}) [openStateW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,state,admitted,reject,request,remaining,allowed,blank,List.take_of_length_le,hq,hst]

def gateW (B : ℕ) := tuple [field B 1,tuple [lit [],tuple [field B 2,field B 3,field B 4,field B 5,field B 6]],tuple [field B 1,field B 2,field B 3,field B 4,field B 5,field B 6]]
noncomputable def gate (B : ℕ) := route B [1,2,3,4,5,6] (gateW B)

theorem gate_run (B : ℕ) (q pk u v tok tab : W) (h : (encodeTuple [q,pk,u,v,tok,tab]).length≤B) :
    (gate B).M.run (encodeTuple [q,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [q,reject (state pk u v tok tab),admitted q pk u v tok tab]) := by
  rw [gate,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[q,pk,u,v,tok,tab]) := (field_len _ _ hw).trans h
  have hq := len q (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [gateW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,state,admitted,reject,request,remaining,allowed,blank,List.take_of_length_le,hq,hpk,hu,hv,htok,htab]

def prepareW (B : ℕ) := tuple [tuple [tuple [lit [],field B 1,field B 6],field B 3,field B 4],field B 2,field B 3,field B 4,field B 5]
noncomputable def prepare (B : ℕ) := route B [1,2,3,4,5,6] (prepareW B)

theorem prepare_run (B : ℕ) (q pk u v tok tab : W) (h : (encodeTuple [q,pk,u,v,tok,tab]).length≤B) :
    (prepare B).M.run (encodeTuple [q,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [request q u v tab,pk,u,v,tok]) := by
  rw [prepare,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[q,pk,u,v,tok,tab]) := (field_len _ _ hw).trans h
  have hq := len q (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [prepareW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,state,admitted,reject,request,remaining,allowed,blank,List.take_of_length_le,hq,hpk,hu,hv,htok,htab]

def openReplyW (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4,field B 5])
noncomputable def openReply (B : ℕ) := route B [1,2,3,4,5] (openReplyW B)

theorem openReply_run (B : ℕ) (r pk u v tok : W) (h : (encodeTuple [r,pk,u,v,tok]).length≤B) :
    (openReply B).M.run (encodeTuple [r,pk,u,v,tok]) = PMF.pure (r ++ encodeTuple [pk,u,v,tok]) := by
  rw [openReply,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[r,pk,u,v,tok]) := (field_len _ _ hw).trans h
  have hr := len r (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  simp (config:={decide:=true}) [openReplyW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,state,admitted,reject,request,remaining,allowed,blank,List.take_of_length_le,hr,hpk,hu,hv,htok]

def saveReplyW (B : ℕ) (hash : Bool) := tuple [if hash then field B 1 else blank 6 (lit []) (field B 1),tuple [field B 3,field B 4,field B 5,if hash then field B 6 else slice 6 1 B,field B 2]]
noncomputable def saveReply (B : ℕ) (hash : Bool) := route B [1,2,3,4,5,6] (saveReplyW B hash)

theorem saveReply_run (B : ℕ) (hash : Bool) (ans tab pk u v tok : W) (h : (encodeTuple [ans,tab,pk,u,v,tok]).length≤B) :
    (saveReply B hash).M.run (encodeTuple [ans,tab,pk,u,v,tok]) = PMF.pure (encodeTuple [allowed hash tok ans,state pk u v (remaining hash tok) tab]) := by
  rw [saveReply,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[ans,tab,pk,u,v,tok]) := (field_len _ _ hw).trans h
  have hans := len ans (by simp)
  have htab := len tab (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have hd : (tok.drop 1).length≤B := by simp; omega
  have htail : tok.tail.length ≤ B := by simpa using hd
  cases hash <;> by_cases ht : tok=[]
  all_goals simp (config:={decide:=true}) [saveReplyW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,state,admitted,reject,request,remaining,allowed,blank,List.take_of_length_le,hans,htab,hpk,hu,hv,htok,List.take_of_length_le htail,ht]

end Foundations.BLSQuotaPorts
