import Definitions.Def_Foundations_Cascade_PacketChain
import Definitions.Def_Foundations_ThresholdBLSVictimPrefix

/-! Route the runtime bitmap, sampled rows and public state through the three overwrite operations of the accountable installer. -/
namespace Foundations.ThresholdBLSRosterRoutes
open SigabaNeo Cslib GlueP Cascade.PacketRoute ShamirRoot Yao.PrepWriter

def pubW (B : ℕ) := tuple [tuple [field B 1,tuple [field B 6],field B 3],field B 1,field B 2,field B 4,field B 5]
noncomputable def pub (B : ℕ) := route B [1,2,3,4,5,6] (pubW B)
theorem pub_run (B : ℕ) (mask state pub wide narrow pk : Word) (h : (encodeTuple [mask,state,pub,wide,narrow,pk]).length≤B) :
    (ThresholdBLSRosterRoutes.pub B).M.run (encodeTuple [mask,state,pub,wide,narrow,pk])=PMF.pure (encodeTuple [encodeTuple [mask,encodeTuple [pk],pub],mask,state,wide,narrow]) := by
  rw [ThresholdBLSRosterRoutes.pub,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_mask := (field_len [mask,state,pub,wide,narrow,pk] mask (by simp)).trans h
  have h_state := (field_len [mask,state,pub,wide,narrow,pk] state (by simp)).trans h
  have h_pub := (field_len [mask,state,pub,wide,narrow,pk] pub (by simp)).trans h
  have h_wide := (field_len [mask,state,pub,wide,narrow,pk] wide (by simp)).trans h
  have h_narrow := (field_len [mask,state,pub,wide,narrow,pk] narrow (by simp)).trans h
  have h_pk := (field_len [mask,state,pub,wide,narrow,pk] pk (by simp)).trans h
  simp (config:={decide:=true}) [pubW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_mask,h_state,h_pub,h_wide,h_narrow,h_pk]

def wideW (B : ℕ) (zero : Word) := tuple [tuple [field B 2,lit zero,field B 4],field B 2,field B 3,field B 1,field B 5]
noncomputable def wide (B : ℕ) (zero : Word) := route B [1,2,3,4,5] (wideW B zero)
theorem wide_run (B : ℕ) (zero : Word) (pub mask state wide narrow : Word) (h : (encodeTuple [pub,mask,state,wide,narrow]).length≤B) :
    (ThresholdBLSRosterRoutes.wide B zero).M.run (encodeTuple [pub,mask,state,wide,narrow])=PMF.pure (encodeTuple [encodeTuple [mask,zero,wide],mask,state,pub,narrow]) := by
  rw [ThresholdBLSRosterRoutes.wide,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_pub := (field_len [pub,mask,state,wide,narrow] pub (by simp)).trans h
  have h_mask := (field_len [pub,mask,state,wide,narrow] mask (by simp)).trans h
  have h_state := (field_len [pub,mask,state,wide,narrow] state (by simp)).trans h
  have h_wide := (field_len [pub,mask,state,wide,narrow] wide (by simp)).trans h
  have h_narrow := (field_len [pub,mask,state,wide,narrow] narrow (by simp)).trans h
  simp (config:={decide:=true}) [wideW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_pub,h_mask,h_state,h_wide,h_narrow]

def narrowW (B : ℕ) (zero : Word) := tuple [tuple [field B 2,lit zero,field B 5],field B 3,field B 4,field B 1]
noncomputable def narrow (B : ℕ) (zero : Word) := route B [1,2,3,4,5] (narrowW B zero)
theorem narrow_run (B : ℕ) (zero : Word) (wide mask state pub narrow : Word) (h : (encodeTuple [wide,mask,state,pub,narrow]).length≤B) :
    (ThresholdBLSRosterRoutes.narrow B zero).M.run (encodeTuple [wide,mask,state,pub,narrow])=PMF.pure (encodeTuple [encodeTuple [mask,zero,narrow],state,pub,wide]) := by
  rw [ThresholdBLSRosterRoutes.narrow,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_wide := (field_len [wide,mask,state,pub,narrow] wide (by simp)).trans h
  have h_mask := (field_len [wide,mask,state,pub,narrow] mask (by simp)).trans h
  have h_state := (field_len [wide,mask,state,pub,narrow] state (by simp)).trans h
  have h_pub := (field_len [wide,mask,state,pub,narrow] pub (by simp)).trans h
  have h_narrow := (field_len [wide,mask,state,pub,narrow] narrow (by simp)).trans h
  simp (config:={decide:=true}) [narrowW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_wide,h_mask,h_state,h_pub,h_narrow]

def finishW (B : ℕ) := tuple [lit [],field B 4,tuple [field B 2,field B 3,field B 1]]
noncomputable def finish (B : ℕ) := route B [1,2,3,4] (finishW B)
theorem finish_run (B : ℕ) (narrow state pub wide : Word) (h : (encodeTuple [narrow,state,pub,wide]).length≤B) :
    (finish B).M.run (encodeTuple [narrow,state,pub,wide])=PMF.pure (encodeTuple [[],wide,encodeTuple [state,pub,narrow]]) := by
  rw [finish,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_narrow := (field_len [narrow,state,pub,wide] narrow (by simp)).trans h
  have h_state := (field_len [narrow,state,pub,wide] state (by simp)).trans h
  have h_pub := (field_len [narrow,state,pub,wide] pub (by simp)).trans h
  have h_wide := (field_len [narrow,state,pub,wide] wide (by simp)).trans h
  simp (config:={decide:=true}) [finishW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_narrow,h_state,h_pub,h_wide]

def unpackW (B : ℕ) := cat (field B 1) (field B 2)
noncomputable def unpack (B : ℕ) := route B [1,2] (unpackW B)
theorem unpack_run (B : ℕ) (raw draw : Word) (h : (encodeTuple [raw,draw]).length≤B) :
    (unpack B).M.run (encodeTuple [raw,draw])=PMF.pure ((raw++draw)) := by
  rw [unpack,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_raw := (field_len [raw,draw] raw (by simp)).trans h
  have h_draw := (field_len [raw,draw] draw (by simp)).trans h
  simp (config:={decide:=true}) [unpackW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_raw,h_draw]

def selectW (B : ℕ) := tuple [field B 3,field B 4,field B 5,field B 6,field B 8,field B 7]
noncomputable def select (B : ℕ) := route B [1,2,3,4,5,6,7,8] (selectW B)
theorem select_run (B : ℕ) (nr dim mask state pub wide pk narrow : Word) (h : (encodeTuple [nr,dim,mask,state,pub,wide,pk,narrow]).length≤B) :
    (select B).M.run (encodeTuple [nr,dim,mask,state,pub,wide,pk,narrow])=PMF.pure (encodeTuple [mask,state,pub,wide,narrow,pk]) := by
  rw [select,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_nr := (field_len [nr,dim,mask,state,pub,wide,pk,narrow] nr (by simp)).trans h
  have h_dim := (field_len [nr,dim,mask,state,pub,wide,pk,narrow] dim (by simp)).trans h
  have h_mask := (field_len [nr,dim,mask,state,pub,wide,pk,narrow] mask (by simp)).trans h
  have h_state := (field_len [nr,dim,mask,state,pub,wide,pk,narrow] state (by simp)).trans h
  have h_pub := (field_len [nr,dim,mask,state,pub,wide,pk,narrow] pub (by simp)).trans h
  have h_wide := (field_len [nr,dim,mask,state,pub,wide,pk,narrow] wide (by simp)).trans h
  have h_pk := (field_len [nr,dim,mask,state,pub,wide,pk,narrow] pk (by simp)).trans h
  have h_narrow := (field_len [nr,dim,mask,state,pub,wide,pk,narrow] narrow (by simp)).trans h
  simp (config:={decide:=true}) [selectW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_nr,h_dim,h_mask,h_state,h_pub,h_wide,h_pk,h_narrow]

end Foundations.ThresholdBLSRosterRoutes
