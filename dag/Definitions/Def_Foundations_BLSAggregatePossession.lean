import Definitions.Def_Foundations_BLSAggregatePorts
/-! # The aggregate proof-of-possession hash port on raw key words -/
namespace Foundations.BLSAggregatePossession
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSAggregateClient BLSRecognition
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateSetup (state view)
open BLSAggregatePortRoutes (reject)
abbrev W := List Bool

def admitW (B : ℕ) := tuple [field B 1,tuple [lit [],tuple [field B 2,field B 3,field B 4,field B 5,field B 6,field B 7]],tuple [field B 1,field B 2,field B 3,field B 4,field B 5,field B 6,field B 7]]
noncomputable def admit (B : ℕ) := route B [1,2,3,4,5,6,7] (admitW B)
theorem admit_run (B : ℕ) (k x pk u v tok tab : W) (h : (encodeTuple [k,x,pk,u,v,tok,tab]).length≤B) :
    (admit B).M.run (encodeTuple [k,x,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [k,reject (state x pk u v tok tab),encodeTuple [k,x,pk,u,v,tok,tab]]) := by
  rw [admit,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[k,x,pk,u,v,tok,tab]) := (field_len _ arg harg).trans h
  have hk := len k (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [admitW,view,state,reject,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem admit_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => admit b) := by
  intro b hb
  simp only [admit,admitW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def lookupArgW (B : ℕ) := tuple [tuple [lit [],tuple [lit [],field B 1,lit []],field B 7],tuple [field B 1,field B 3],field B 2,field B 3,field B 4,field B 5,field B 6]
noncomputable def lookupArg (B : ℕ) := route B [1,2,3,4,5,6,7] (lookupArgW B)
theorem lookupArg_run (B : ℕ) (k x pk u v tok tab : W) (h : (encodeTuple [k,x,pk,u,v,tok,tab]).length≤B) :
    (lookupArg B).M.run (encodeTuple [k,x,pk,u,v,tok,tab]) = PMF.pure (encodeTuple [encodeTuple [[],encodeTuple [[],k,[]],tab],encodeTuple [k,pk],x,pk,u,v,tok]) := by
  rw [lookupArg,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[k,x,pk,u,v,tok,tab]) := (field_len _ arg harg).trans h
  have hk := len k (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [lookupArgW,view,state,reject,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem lookupArg_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => lookupArg b) := by
  intro b hb
  simp only [lookupArg,lookupArgW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def flatW (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4,field B 5,field B 6,field B 7])
noncomputable def flat (B : ℕ) := route B [1,2,3,4,5,6,7] (flatW B)
theorem flat_run (B : ℕ) (r cmp x pk u v tok : W) (h : (encodeTuple [r,cmp,x,pk,u,v,tok]).length≤B) :
    (flat B).M.run (encodeTuple [r,cmp,x,pk,u,v,tok]) = PMF.pure (r++encodeTuple [cmp,x,pk,u,v,tok]) := by
  rw [flat,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[r,cmp,x,pk,u,v,tok]) := (field_len _ arg harg).trans h
  have hr := len r (by simp)
  have hcmp := len cmp (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  simp (config:={decide:=true}) [flatW,view,state,reject,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hr,List.take_of_length_le hcmp,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok]

theorem flat_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => flat b) := by
  intro b hb
  simp only [flat,flatW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def cmpArgW (B : ℕ) := tuple [field B 4,field B 2,field B 3,field B 5,field B 6,field B 7,field B 8,field B 9]
noncomputable def cmpArg (B : ℕ) := route B [1,2,3,4,5,6,7,8,9] (cmpArgW B)
theorem cmpArg_run (B : ℕ) (m r tab cmp x pk u v tok : W) (h : (encodeTuple [m,r,tab,cmp,x,pk,u,v,tok]).length≤B) :
    (cmpArg B).M.run (encodeTuple [m,r,tab,cmp,x,pk,u,v,tok]) = PMF.pure (encodeTuple [cmp,r,tab,x,pk,u,v,tok]) := by
  rw [cmpArg,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[m,r,tab,cmp,x,pk,u,v,tok]) := (field_len _ arg harg).trans h
  have hm := len m (by simp)
  have hr := len r (by simp)
  have htab := len tab (by simp)
  have hcmp := len cmp (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  simp (config:={decide:=true}) [cmpArgW,view,state,reject,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hm,List.take_of_length_le hr,List.take_of_length_le htab,List.take_of_length_le hcmp,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok]

theorem cmpArg_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => cmpArg b) := by
  intro b hb
  simp only [cmpArg,cmpArgW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def unboxW (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4,field B 5,field B 6,field B 7,field B 8])
noncomputable def unbox (B : ℕ) := route B [1,2,3,4,5,6,7,8] (unboxW B)
theorem unbox_run (B : ℕ) (eqw r tab x pk u v tok : W) (h : (encodeTuple [eqw,r,tab,x,pk,u,v,tok]).length≤B) :
    (unbox B).M.run (encodeTuple [eqw,r,tab,x,pk,u,v,tok]) = PMF.pure (eqw++encodeTuple [r,tab,x,pk,u,v,tok]) := by
  rw [unbox,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (harg : arg∈[eqw,r,tab,x,pk,u,v,tok]) := (field_len _ arg harg).trans h
  have heqw := len eqw (by simp)
  have hr := len r (by simp)
  have htab := len tab (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  simp (config:={decide:=true}) [unboxW,view,state,reject,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le heqw,List.take_of_length_le hr,List.take_of_length_le htab,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok]

theorem unbox_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => unbox b) := by
  intro b hb
  simp only [unbox,unboxW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def replyArgW (B : ℕ) := tuple [tuple [test 1 0 (lit [false]) (lit [true]),field B 2,field B 6,field B 7],field B 3,field B 4,field B 5,field B 6,field B 7,field B 8]
noncomputable def replyArg (B : ℕ) := route B [1,2,3,4,5,6,7,8] (replyArgW B)

theorem replyArg_run (B : ℕ) (same : Bool) (r tab x pk u v tok : W)
    (h : (encodeTuple [[same],r,tab,x,pk,u,v,tok]).length≤B) :
    (replyArg B).M.run (encodeTuple [[same],r,tab,x,pk,u,v,tok]) =
      PMF.pure (encodeTuple [encodeTuple [[!same],r,u,v],tab,x,pk,u,v,tok]) := by
  rw [replyArg,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (z : W) (hz : z∈[[same],r,tab,x,pk,u,v,tok]) := (field_len _ z hz).trans h
  have hr := len r (by simp)
  have ht := len tab (by simp)
  have hx := len x (by simp)
  have hk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  cases same <;> simp (config:={decide:=true}) [replyArgW,lit,value_tuple,field,slice,test,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le hr,List.take_of_length_le ht,List.take_of_length_le hx,List.take_of_length_le hk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok]

noncomputable def afterEq (P : Certified.Params) (B : ℕ) :=
  chain (unbox B) fun C => carry (replyArg C) (BLSSourceReply.stage P true) BLSAggregatePortRoutes.store
noncomputable def afterLookup (P : Certified.Params) (B : ℕ) :=
  chain (flat B) fun C => carry (cmpArg C) (fun _ => GQTape.compareWords (BLSSingleCapacity.k P)) (afterEq P)
noncomputable def authorized (P : Certified.Params) (Q t L N B : ℕ) :=
  carry (lookupArg B) (fun _ => BLSRecognizedLookup.lookup P Q t (BLSAggregateIndex.width P L) N) (afterLookup P)
noncomputable def machine (P : Certified.Params) (K : Subgroup P) (Q t L N B : ℕ) :=
  chain (BLSQuotaPorts.openState B) fun C => BLSAggregatePorts.gated K admit (authorized P Q t L N) C

theorem after_run (P : Certified.Params) (B : ℕ) (k pk : Key P) (e : Entry P) (a b : Scalar P) (tab x tok : W)
    (h : (encodeTuple [encodeTuple [[e.1],(BLSPrivateLookup.wire P e).2,tab],encodeTuple [k.val,pk.val],x,pk.val,P.val.g1 a.val,P.val.g1 b.val,tok]).length≤B) :
    (afterLookup P B).M.run (encodeTuple [encodeTuple [[e.1],(BLSPrivateLookup.wire P e).2,tab],encodeTuple [k.val,pk.val],x,pk.val,P.val.g1 a.val,P.val.g1 b.val,tok]) =
      PMF.pure (encodeTuple [BLSSimulation.hashWord P (BLSArithmetic.point P b.val) (!decide (k.val=pk.val)) e.2,
        state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok tab]) := by
  apply pure_chain _ _ _ _ ((flat_run _ _ _ _ _ _ _ _ h).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
  intro h₁
  apply pure_carry _ _ _ _ _ (encodeTuple [[decide (k.val=pk.val)]]) _ (cmpArg_run _ _ _ _ _ _ _ _ _ _ h₁)
  · intro _; exact GQTape.compare_run _ _ _ (BLSAggregateIndex.key_len P k).le (BLSAggregateIndex.key_len P pk).le
  · intro h₂
    apply pure_chain _ _ _ _ ((unbox_run _ _ _ _ _ _ _ _ _ h₂).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
    intro h₃
    apply pure_carry _ _ _ _ _ _ _ (replyArg_run _ _ _ _ _ _ _ _ _ h₃)
    · intro hl
      exact BLSSourceReply.law P true _ a b e.2 _ ((field_len _ _ List.mem_cons_self).trans hl)
    · intro hl
      exact BLSAggregatePortRoutes.store_run _ _ _ _ _ _ _ _ hl

variable {I : Type} [DecidableEq I] (P : Certified.Params) (code : I ↪ ROM.Word)
local instance : BEq (Idx P I) := instBEqOfDecidableEq

theorem accepted (Q t L N B : ℕ) (k pk : Key P) (a b : Scalar P) (x tok : W) (st : BLSAggregateSample.Dict (I:=I) P)
    (bound : ∀ i,(code i).length≤L) (hn : st.length≤N)
    (h : (encodeTuple [k.val,x,pk.val,P.val.g1 a.val,P.val.g1 b.val,tok,BLSAggregateSample.table P code st]).length≤B) :
    (authorized P Q t L N B).M.run (encodeTuple [k.val,x,pk.val,P.val.g1 a.val,P.val.g1 b.val,tok,BLSAggregateSample.table P code st]) =
      (BLSAggregateSample.read (I:=I) P Q t (.inr k) st).map fun z => encodeTuple
        [BLSSimulation.hashWord P (BLSArithmetic.point P b.val) (!decide (k.val=pk.val)) z.1.2,
        state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code z.2)] := by
  let F := BLSAggregateSample.read (I:=I) P Q t (.inr k) st
  rw [←PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ _ (lookupArg_run _ _ _ _ _ _ _ _ h) F
    (fun z => BLSAggregateSample.result P code z.1.1 z.1 z.2)
  · intro _;exact BLSAggregateIndex.access P code Q t L N bound (.inr k) st hn
  · intro z _ hl;exact after_run P _ k pk z.1 a b _ x tok hl

theorem run (K : Subgroup P) (Q t L N B : ℕ) (pk : Key P) (a b : Scalar P) (w x tok : W)
    (st : BLSAggregateSample.Dict (I:=I) P) (bound : ∀ i,(code i).length≤L) (hn : st.length≤N)
    (h : (encodeTuple [w,state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)]).length≤B) :
    (machine P K Q t L N B).M.run (encodeTuple [w,state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)]) =
      match readKey P w with
      | none => PMF.pure (reject (state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code st)))
      | some k => (BLSAggregateSample.read (I:=I) P Q t (.inr k) st).map fun z => encodeTuple
          [BLSSimulation.hashWord P (BLSArithmetic.point P b.val) (!decide (k.val=pk.val)) z.1.2,
           state x pk.val (P.val.g1 a.val) (P.val.g1 b.val) tok (BLSAggregateSample.table P code z.2)] := by
  classical
  apply pure_chain _ _ _ _ ((BLSQuotaPorts.openState_run _ _ _ h).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
  intro h₁
  obtain ⟨eq,h₂⟩ := BLSAggregatePorts.gated_law K admit (authorized P Q t L N) _ _ _ _ _ (admit_run _ _ _ _ _ _ _ _ h₁)
  apply eq.trans
  by_cases hk : w∈keys P
  · simp only [readKey,hk,dif_pos,ite_true];exact accepted P code Q t L N _ ⟨w,hk⟩ pk a b x tok st bound hn h₂
  · simp [readKey,hk]
end Foundations.BLSAggregatePossession
