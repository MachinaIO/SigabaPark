import Definitions.Def_Foundations_BLSQuotaMachine
import Definitions.Def_Foundations_BLSNormalize

/-! # Wire routing for the terminal forgery processor -/
namespace Foundations.BLSTerminalPorts
open SigabaNeo Cslib ROM GlueP Cascade.PacketRoute ShamirRoot Yao.PrepWriter
abbrev W := List Bool

def pairGateW (B : ℕ) := tuple [field B 1,lit [],cat (field B 1) (field B 2)]
noncomputable def pairGate (B : ℕ) := route B [1,2] (pairGateW B)

theorem pairGate_run (B : ℕ) (w st : W) (h : (encodeTuple [w,st]).length≤B) :
    (pairGate B).M.run (encodeTuple [w,st]) = PMF.pure (encodeTuple [w,[],w++st]) := by
  rw [pairGate,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[w,st]) := (field_len _ _ hx).trans h
  have hw := len w (by simp)
  have hst := len st (by simp)
  simp (config:={decide:=true}) [pairGateW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,BLSQuotaPorts.state,BLSRecognizedLookup.packet,List.take_of_length_le,hw,hst]

def messageGateW (B : ℕ) := tuple [field B 1,lit [],tuple [tuple [lit [],field B 1,field B 7],field B 4,field B 2]]
noncomputable def messageGate (B : ℕ) := route B [1,2,3,4,5,6,7] (messageGateW B)

theorem messageGate_run (B : ℕ) (m sig pk u v tok tab : W) (h : (encodeTuple [m,sig,pk,u,v,tok,tab]).length≤B) :
    (messageGate B).M.run (encodeTuple [m,sig,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [m,[],encodeTuple [encodeTuple [[],m,tab],u,sig]]) := by
  rw [messageGate,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[m,sig,pk,u,v,tok,tab]) := (field_len _ _ hw).trans h
  have hm := len m (by simp)
  have hsig := len sig (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [messageGateW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,BLSQuotaPorts.state,BLSRecognizedLookup.packet,List.take_of_length_le,hm,hsig,hpk,hu,hv,htok,htab]

def scalarInputW (B : ℕ) := tuple [field B 2,field B 4,field B 5]
noncomputable def scalarInput (B : ℕ) := route B [1,2,3,4,5] (scalarInputW B)

theorem scalarInput_run (B : ℕ) (mark r tab u sig : W) (h : (encodeTuple [mark,r,tab,u,sig]).length≤B) :
    (scalarInput B).M.run (encodeTuple [mark,r,tab,u,sig]) = PMF.pure (encodeTuple [r,u,sig]) := by
  rw [scalarInput,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[mark,r,tab,u,sig]) := (field_len _ _ hw).trans h
  have hmark := len mark (by simp)
  have hr := len r (by simp)
  have htab := len tab (by simp)
  have hu := len u (by simp)
  have hsig := len sig (by simp)
  simp (config:={decide:=true}) [scalarInputW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,BLSQuotaPorts.state,BLSRecognizedLookup.packet,List.take_of_length_le,hmark,hr,htab,hu,hsig]

end Foundations.BLSTerminalPorts
