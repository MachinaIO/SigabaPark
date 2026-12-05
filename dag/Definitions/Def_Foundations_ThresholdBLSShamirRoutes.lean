import Definitions.Def_Foundations_Cascade_PacketChain
import Definitions.Def_Foundations_ThresholdBLSVictimPrefix

/-! Carry the source state and coalition through the randomized Shamir row computation and the share disclosure pass. -/
namespace Foundations.ThresholdBLSShamirRoutes
open SigabaNeo Cslib GlueP Cascade.PacketRoute ShamirRoot Yao.PrepWriter

def prepareW (B : ℕ) := tuple [tuple [field B 1,field B 2],field B 1,field B 3]
noncomputable def prepare (B : ℕ) := route B [1,2,3] (prepareW B)
theorem prepare_run (B : ℕ) (mask pk state : Word) (h : (encodeTuple [mask,pk,state]).length≤B) :
    (prepare B).M.run (encodeTuple [mask,pk,state])=PMF.pure (encodeTuple [encodeTuple [mask,pk],mask,state]) := by
  rw [prepare,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_mask := (field_len [mask,pk,state] mask (by simp)).trans h
  have h_pk := (field_len [mask,pk,state] pk (by simp)).trans h
  have h_state := (field_len [mask,pk,state] state (by simp)).trans h
  simp (config:={decide:=true}) [prepareW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_mask,h_pk,h_state]

def openDrawW (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3])
noncomputable def openDraw (B : ℕ) := route B [1,2,3] (openDrawW B)
theorem openDraw_run (B : ℕ) (bundle mask state : Word) (h : (encodeTuple [bundle,mask,state]).length≤B) :
    (openDraw B).M.run (encodeTuple [bundle,mask,state])=PMF.pure ((bundle++encodeTuple [mask,state])) := by
  rw [openDraw,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_bundle := (field_len [bundle,mask,state] bundle (by simp)).trans h
  have h_mask := (field_len [bundle,mask,state] mask (by simp)).trans h
  have h_state := (field_len [bundle,mask,state] state (by simp)).trans h
  simp (config:={decide:=true}) [openDrawW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_bundle,h_mask,h_state]

def discloseW (B : ℕ) := tuple [tuple [field B 6,field B 5],field B 7,field B 2,field B 1,field B 3,field B 4]
noncomputable def disclose (B : ℕ) := route B [1,2,3,4,5,6,7] (discloseW B)
theorem disclose_run (B : ℕ) (pub pk c b fields mask state : Word) (h : (encodeTuple [pub,pk,c,b,fields,mask,state]).length≤B) :
    (disclose B).M.run (encodeTuple [pub,pk,c,b,fields,mask,state])=PMF.pure (encodeTuple [encodeTuple [mask,fields],state,pk,pub,c,b]) := by
  rw [disclose,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_pub := (field_len [pub,pk,c,b,fields,mask,state] pub (by simp)).trans h
  have h_pk := (field_len [pub,pk,c,b,fields,mask,state] pk (by simp)).trans h
  have h_c := (field_len [pub,pk,c,b,fields,mask,state] c (by simp)).trans h
  have h_b := (field_len [pub,pk,c,b,fields,mask,state] b (by simp)).trans h
  have h_fields := (field_len [pub,pk,c,b,fields,mask,state] fields (by simp)).trans h
  have h_mask := (field_len [pub,pk,c,b,fields,mask,state] mask (by simp)).trans h
  have h_state := (field_len [pub,pk,c,b,fields,mask,state] state (by simp)).trans h
  simp (config:={decide:=true}) [discloseW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_pub,h_pk,h_c,h_b,h_fields,h_mask,h_state]

def installW (B : ℕ) := tuple [field B 5,field B 6,tuple [field B 2,field B 3,field B 4,field B 1]]
noncomputable def install (B : ℕ) := route B [1,2,3,4,5,6] (installW B)
theorem install_run (B : ℕ) (shares state pk pub c b : Word) (h : (encodeTuple [shares,state,pk,pub,c,b]).length≤B) :
    (install B).M.run (encodeTuple [shares,state,pk,pub,c,b])=PMF.pure (encodeTuple [c,b,encodeTuple [state,pk,pub,shares]]) := by
  rw [install,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_shares := (field_len [shares,state,pk,pub,c,b] shares (by simp)).trans h
  have h_state := (field_len [shares,state,pk,pub,c,b] state (by simp)).trans h
  have h_pk := (field_len [shares,state,pk,pub,c,b] pk (by simp)).trans h
  have h_pub := (field_len [shares,state,pk,pub,c,b] pub (by simp)).trans h
  have h_c := (field_len [shares,state,pk,pub,c,b] c (by simp)).trans h
  have h_b := (field_len [shares,state,pk,pub,c,b] b (by simp)).trans h
  simp (config:={decide:=true}) [installW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_shares,h_state,h_pk,h_pub,h_c,h_b]

end Foundations.ThresholdBLSShamirRoutes
