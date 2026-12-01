import Definitions.Def_Foundations_BLSAggregateReply
import Definitions.Def_Foundations_BLSAggregateRowParse
/-! # Aggregate public-port wire layouts and admission gates -/
namespace Foundations.BLSAggregatePortRoutes
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSRecognition
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateSetup (view state)
abbrev W := List Bool
def reject (st : W) := encodeTuple [[],st]
def normalized (k m x pk u v tok tab : W) := encodeTuple [k,m,x,pk,u,v,tok,tab]

def ownW (B : ℕ) := tuple [field B 3,field B 1,field B 2,field B 3,field B 4,field B 5,field B 6,field B 7]
noncomputable def own (B : ℕ) := route B [1,2,3,4,5,6,7] (ownW B)
theorem own_run (B : ℕ) (m x pk u v tok tab : W) (h : (encodeTuple [m,x,pk,u,v,tok,tab]).length≤B) :
    (own B).M.run (encodeTuple [m,x,pk,u,v,tok,tab]) = PMF.pure (normalized pk m x pk u v tok tab) := by
  rw [own,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[m,x,pk,u,v,tok,tab]) := (field_len _ arg harg).trans h
  have hm := len m (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [ownW,view,state,reject,normalized,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hm,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem own_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => own b) := by
  intro b hb
  simp only [own,ownW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def openPairW (B : ℕ) := tuple [field B 1,tuple [lit [],tuple [field B 2,field B 3,field B 4,field B 5,field B 6,field B 7]],cat (field B 1) (tuple [field B 2,field B 3,field B 4,field B 5,field B 6,field B 7])]
noncomputable def openPair (B : ℕ) := route B [1,2,3,4,5,6,7] (openPairW B)
theorem openPair_run (B : ℕ) (w x pk u v tok tab : W) (h : (encodeTuple [w,x,pk,u,v,tok,tab]).length≤B) :
    (openPair B).M.run (encodeTuple [w,x,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [w,reject (state x pk u v tok tab),w++state x pk u v tok tab]) := by
  rw [openPair,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[w,x,pk,u,v,tok,tab]) := (field_len _ arg harg).trans h
  have hw := len w (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [openPairW,view,state,reject,normalized,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hw,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem openPair_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => openPair b) := by
  intro b hb
  simp only [openPair,openPairW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def keyGateW (B : ℕ) := tuple [field B 1,tuple [lit [],tuple [field B 3,field B 4,field B 5,field B 6,field B 7,field B 8]],tuple [field B 1,field B 2,field B 3,field B 4,field B 5,field B 6,field B 7,field B 8]]
noncomputable def keyGate (B : ℕ) := route B [1,2,3,4,5,6,7,8] (keyGateW B)
theorem keyGate_run (B : ℕ) (k m x pk u v tok tab : W) (h : (encodeTuple [k,m,x,pk,u,v,tok,tab]).length≤B) :
    (keyGate B).M.run (encodeTuple [k,m,x,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [k,reject (state x pk u v tok tab),normalized k m x pk u v tok tab]) := by
  rw [keyGate,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[k,m,x,pk,u,v,tok,tab]) := (field_len _ arg harg).trans h
  have hk := len k (by simp)
  have hm := len m (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [keyGateW,view,state,reject,normalized,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hm,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem keyGate_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => keyGate b) := by
  intro b hb
  simp only [keyGate,keyGateW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def messageGateW (B : ℕ) := tuple [field B 2,tuple [lit [],tuple [field B 3,field B 4,field B 5,field B 6,field B 7,field B 8]],tuple [field B 1,field B 2,field B 3,field B 4,field B 5,field B 6,field B 7,field B 8]]
noncomputable def messageGate (B : ℕ) := route B [1,2,3,4,5,6,7,8] (messageGateW B)
theorem messageGate_run (B : ℕ) (k m x pk u v tok tab : W) (h : (encodeTuple [k,m,x,pk,u,v,tok,tab]).length≤B) :
    (messageGate B).M.run (encodeTuple [k,m,x,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [m,reject (state x pk u v tok tab),normalized k m x pk u v tok tab]) := by
  rw [messageGate,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[k,m,x,pk,u,v,tok,tab]) := (field_len _ arg harg).trans h
  have hk := len k (by simp)
  have hm := len m (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [messageGateW,view,state,reject,normalized,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hm,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem messageGate_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => messageGate b) := by
  intro b hb
  simp only [messageGate,messageGateW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def quotaGateW (B : ℕ) := tuple [field B 7,tuple [lit [],tuple [field B 3,field B 4,field B 5,field B 6,field B 7,field B 8]],tuple [field B 1,field B 2,field B 3,field B 4,field B 5,field B 6,field B 7,field B 8]]
noncomputable def quotaGate (B : ℕ) := route B [1,2,3,4,5,6,7,8] (quotaGateW B)
theorem quotaGate_run (B : ℕ) (k m x pk u v tok tab : W) (h : (encodeTuple [k,m,x,pk,u,v,tok,tab]).length≤B) :
    (quotaGate B).M.run (encodeTuple [k,m,x,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [tok,reject (state x pk u v tok tab),normalized k m x pk u v tok tab]) := by
  rw [quotaGate,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[k,m,x,pk,u,v,tok,tab]) := (field_len _ arg harg).trans h
  have hk := len k (by simp)
  have hm := len m (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [quotaGateW,view,state,reject,normalized,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hm,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem quotaGate_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => quotaGate b) := by
  intro b hb
  simp only [quotaGate,quotaGateW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def callArgsW (hash : Bool) (B : ℕ) := tuple [tuple [field B 1,field B 2,field B 4,field B 5,field B 6,field B 8],field B 3,field B 4,field B 5,field B 6,if hash then field B 7 else slice 7 1 B]
noncomputable def callArgs (hash : Bool) (B : ℕ) := route B [1,2,3,4,5,6,7,8] (callArgsW hash B)
theorem callArgs_run (hash : Bool) (B : ℕ) (k m x pk u v tok tab : W) (h : (encodeTuple [k,m,x,pk,u,v,tok,tab]).length≤B) :
    (callArgs hash B).M.run (encodeTuple [k,m,x,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [encodeTuple [k,m,pk,u,v,tab],x,pk,u,v,if hash then tok else tok.drop 1]) := by
  rw [callArgs,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[k,m,x,pk,u,v,tok,tab]) := (field_len _ arg harg).trans h
  have hk := len k (by simp)
  have hm := len m (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  cases hash <;> simp (config:={decide:=true}) [callArgsW,view,state,reject,normalized,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hm,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

  rw [List.take_of_length_le (show tok.tail.length≤B by simp;omega)]

theorem callArgs_bound {ι : Type} {z : ι → ℕ} (hash : Bool) : BLSRouteCost.Controlled z (fun _ b => callArgs hash b) := by
  intro b hb
  cases hash <;> simp only [callArgs,callArgsW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def flattenW (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4,field B 5,field B 6])
noncomputable def flatten (B : ℕ) := route B [1,2,3,4,5,6] (flattenW B)
theorem flatten_run (B : ℕ) (r x pk u v tok : W) (h : (encodeTuple [r,x,pk,u,v,tok]).length≤B) :
    (flatten B).M.run (encodeTuple [r,x,pk,u,v,tok]) = PMF.pure (r++encodeTuple [x,pk,u,v,tok]) := by
  rw [flatten,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[r,x,pk,u,v,tok]) := (field_len _ arg harg).trans h
  have hr := len r (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  simp (config:={decide:=true}) [flattenW,view,state,reject,normalized,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hr,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok]

theorem flatten_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => flatten b) := by
  intro b hb
  simp only [flatten,flattenW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def storeW (B : ℕ) := tuple [field B 1,tuple [field B 3,field B 4,field B 5,field B 6,field B 7,field B 2]]
noncomputable def store (B : ℕ) := route B [1,2,3,4,5,6,7] (storeW B)
theorem store_run (B : ℕ) (ans tab x pk u v tok : W) (h : (encodeTuple [ans,tab,x,pk,u,v,tok]).length≤B) :
    (store B).M.run (encodeTuple [ans,tab,x,pk,u,v,tok]) = PMF.pure (encodeTuple [ans,state x pk u v tok tab]) := by
  rw [store,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[ans,tab,x,pk,u,v,tok]) := (field_len _ arg harg).trans h
  have hans := len ans (by simp)
  have htab := len tab (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  simp (config:={decide:=true}) [storeW,view,state,reject,normalized,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hans,List.take_of_length_le htab,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok]

theorem store_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => store b) := by
  intro b hb
  simp only [store,storeW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow
end Foundations.BLSAggregatePortRoutes
