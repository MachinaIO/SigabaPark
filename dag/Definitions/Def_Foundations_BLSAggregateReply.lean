import Definitions.Def_Foundations_BLSAggregateSetup
/-! # Shared-table aggregate signing and message-hash replies
The key-equality test runs on the submitted key and the actual challenge key.
The public hash variant determines the second private index and whether the
challenge point contributes. The two indices can coincide. -/
namespace Foundations.BLSAggregateReply
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSAggregateROM BLSAggregateClient
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateSetup (view state)
abbrev W := List Bool

def compareArgW (B : ℕ) := tuple [tuple [field B 1,field B 3],field B 1,field B 2,field B 4,field B 5,field B 6]
noncomputable def compareArg (B : ℕ) := route B [1,2,3,4,5,6] (compareArgW B)
theorem compareArg_run (B : ℕ) (k m pk u v tab : W) (h : (encodeTuple [k,m,pk,u,v,tab]).length≤B) :
    (compareArg B).M.run (encodeTuple [k,m,pk,u,v,tab]) = PMF.pure (encodeTuple [encodeTuple [k,pk],k,m,u,v,tab]) := by
  rw [compareArg,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[k,m,pk,u,v,tab]) := (field_len _ x hx).trans h
  have hk := len k (by simp)
  have hm := len m (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [compareArgW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hm,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htab]

theorem compareArg_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => compareArg b) := by
  intro b hb
  simp only [compareArg,compareArgW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def unboxW (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4,field B 5,field B 6])
noncomputable def unbox (B : ℕ) := route B [1,2,3,4,5,6] (unboxW B)
theorem unbox_run (B : ℕ) (eqw k m u v tab : W) (h : (encodeTuple [eqw,k,m,u,v,tab]).length≤B) :
    (unbox B).M.run (encodeTuple [eqw,k,m,u,v,tab]) = PMF.pure (eqw++encodeTuple [k,m,u,v,tab]) := by
  rw [unbox,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[eqw,k,m,u,v,tab]) := (field_len _ x hx).trans h
  have heqw := len eqw (by simp)
  have hk := len k (by simp)
  have hm := len m (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [unboxW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le heqw,List.take_of_length_le hk,List.take_of_length_le hm,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htab]

theorem unbox_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => unbox b) := by
  intro b hb
  simp only [unbox,unboxW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def markIndex (m : W) := encodeTuple [[false],[],m]
def maskIndex (pop : Bool) (k m : W) := if pop then markIndex m else encodeTuple [[true],k,m]
def packet (pop same : Bool) (P : Certified.Params) (k m u v tab : W) :=
  encodeTuple [encodeTuple [markIndex m,maskIndex pop k m,tab],u,if pop || same then v else P.val.g1 0]

def prepareW (P : Certified.Params) (pop : Bool) (B : ℕ) :=
  let j := tuple [lit [false],lit [],field B 3]
  let h := if pop then j else tuple [lit [true],field B 2,field B 3]
  tuple [tuple [j,h,field B 6], field B 4,if pop then field B 5 else test 1 0 (field B 5) (lit (P.val.g1 0))]
noncomputable def prepare (P : Certified.Params) (pop : Bool) (B : ℕ) := route B [1,2,3,4,5,6] (prepareW P pop B)

theorem prepare_run (P : Certified.Params) (pop same : Bool) (B : ℕ) (k m u v tab : W)
    (h : (encodeTuple [[same],k,m,u,v,tab]).length≤B) :
    (prepare P pop B).M.run (encodeTuple [[same],k,m,u,v,tab]) = PMF.pure (packet pop same P k m u v tab) := by
  rw [prepare,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[[same],k,m,u,v,tab]) := (field_len _ x hx).trans h
  have hk := len k (by simp)
  have hm := len m (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have ht := len tab (by simp)
  cases same <;> cases pop <;> simp (config:={decide:=true}) [prepareW,packet,markIndex,maskIndex,value_tuple,field,slice,lit,test,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hm,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le ht]

noncomputable def answer (P : Certified.Params) (hash : Bool) (Q t L N B : ℕ) :=
  chain (first B (BLSAggregateSample.machine P Q t (BLSAggregateIndex.width P L) N B)) (BLSTableReply.finish P hash)
noncomputable def machine (P : Certified.Params) (pop hash : Bool) (Q t L N B : ℕ) :=
  carry (compareArg B) (fun _ => GQTape.compareWords (BLSSingleCapacity.k P)) (fun C =>
    chain (unbox C) (fun D => chain (prepare P pop D) (answer P hash Q t L N)))

variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ ROM.Word)
local instance : BEq (Idx P I) := instBEqOfDecidableEq

theorem answer_run (pop hash : Bool) (Q t L N B : ℕ) (k : Key P) (i : I) (a b : Scalar P)
    (st : BLSAggregateSample.Dict (I:=I) P) (bound : ∀ i,(code i).length≤L) (hn : st.length<N)
    (same : Bool) (h : (packet pop same P k.val (code i) (P.val.g1 a.val) (P.val.g1 b.val) (BLSAggregateSample.table P code st)).length≤B) :
    (answer P hash Q t L N B).M.run (packet pop same P k.val (code i) (P.val.g1 a.val) (P.val.g1 b.val) (BLSAggregateSample.table P code st)) =
      (ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (sample P pop k i) st).map
        (fun z => encodeTuple [BLSTableReply.reply P hash a (if pop || same then b else 0) z.1,BLSAggregateSample.table P code z.2]) := by
  let b' : Scalar P := if pop || same then b else 0
  let input := encodeTuple [BLSAggregateSample.tag P code (.inl (none,i)),BLSAggregateSample.tag P code (.inl ((if pop then none else some k),i)),BLSAggregateSample.table P code st]
  have eqp : packet pop same P k.val (code i) (P.val.g1 a.val) (P.val.g1 b.val) (BLSAggregateSample.table P code st) =
      encodeTuple [input,P.val.g1 a.val,P.val.g1 b'.val] := by
    cases pop <;> cases same <;> rfl
  rw [eqp] at h ⊢
  let F := ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (sample P pop k i) st
  let en := fun z : Entry P × BLSAggregateSample.Dict (I:=I) P =>
    encodeTuple [BLSAggregateSample.result P code z.1.1 z.1 z.2,P.val.g1 a.val,P.val.g1 b'.val]
  rw [←PMF.bind_pure_comp]
  apply map_chain _ _ _ F en
  · rw [first_run _ _ _ _ h,BLSAggregateSample.sample_law P code Q t L N B pop k i st bound hn ((field_len _ _ List.mem_cons_self).trans h),PMF.map_comp]
    rfl
  · intro z _ hz
    exact BLSTableReply.finish_run P hash _ z.1 a b' (BLSCacheMachine.repr (BLSAggregateSample.tag P code) (BLSPrivateLookup.wire P) z.2) hz

theorem run (pop hash : Bool) (Q t L N B : ℕ) (pk k : Key P) (i : I) (a b : Scalar P)
    (st : BLSAggregateSample.Dict (I:=I) P) (bound : ∀ i,(code i).length≤L) (hn : st.length<N)
    (h : (encodeTuple [k.val,code i,pk.val,P.val.g1 a.val,P.val.g1 b.val,BLSAggregateSample.table P code st]).length≤B) :
    (machine P pop hash Q t L N B).M.run (encodeTuple [k.val,code i,pk.val,P.val.g1 a.val,P.val.g1 b.val,BLSAggregateSample.table P code st]) =
      (ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (sample P pop k i) st).map
        (fun z => encodeTuple [BLSTableReply.reply P hash a (if pop || decide (k.val=pk.val) then b else 0) z.1,BLSAggregateSample.table P code z.2]) := by
  apply pure_carry _ _ _ _ _ (encodeTuple [[decide (k.val=pk.val)]]) _ (compareArg_run _ _ _ _ _ _ _ h)
  · intro _;exact GQTape.compare_run _ _ _ (BLSAggregateIndex.key_len P k).le (BLSAggregateIndex.key_len P pk).le
  · intro h₁
    apply pure_chain _ _ _ _ ((unbox_run _ _ _ _ _ _ _ h₁).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
    intro h₂
    apply pure_chain _ _ _ _ (prepare_run P pop _ _ _ _ _ _ _ h₂)
    intro h₃
    exact answer_run P code pop hash Q t L N _ k i a b st bound hn _ h₃
end Foundations.BLSAggregateReply
