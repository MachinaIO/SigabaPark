import Definitions.Def_Foundations_BLSAggregateReply
import Definitions.Def_Foundations_BLSAggregateRow

/-! # Three adaptive private-table accesses for one submitted aggregate row -/
namespace Foundations.BLSAggregateLoadRow
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSAggregateClient
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateSetup (state view)
abbrev W := List Bool

def sampleArgsW (pop : Bool) (B : ℕ) := tuple [tuple [tuple [lit [false],lit [],field B 3],if pop then tuple [lit [false],lit [],field B 3] else tuple [lit [true],field B 2,field B 3],field B 6],field B 1,field B 2,field B 4,field B 5]
noncomputable def sampleArgs (pop : Bool) (B : ℕ) := route B [1,2,3,4,5,6] (sampleArgsW pop B)
theorem sampleArgs_run (pop : Bool) (B : ℕ) (same k m proof ctx tab : W) (h : (encodeTuple [same,k,m,proof,ctx,tab]).length≤B) :
    (sampleArgs pop B).M.run (encodeTuple [same,k,m,proof,ctx,tab]) = PMF.pure (encodeTuple [encodeTuple [BLSAggregateReply.markIndex m,BLSAggregateReply.maskIndex pop k m,tab],same,k,proof,ctx]) := by
  rw [sampleArgs,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[same,k,m,proof,ctx,tab]) := (field_len _ x hx).trans h
  have hsame := len same (by simp)
  have hk := len k (by simp)
  have hm := len m (by simp)
  have hproof := len proof (by simp)
  have hctx := len ctx (by simp)
  have htab := len tab (by simp)
  cases pop <;> simp (config:={decide:=true}) [sampleArgsW,BLSAggregateReply.markIndex,BLSAggregateReply.maskIndex,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hsame,List.take_of_length_le hk,List.take_of_length_le hm,List.take_of_length_le hproof,List.take_of_length_le hctx,List.take_of_length_le htab]

theorem sampleArgs_bound {ι : Type} {z : ι → ℕ} (pop : Bool) : BLSRouteCost.Controlled z (fun _ b => sampleArgs pop b) := by
  intro b hb
  cases pop <;> simp only [sampleArgs,sampleArgsW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def openSampleW (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4,field B 5])
noncomputable def openSample (B : ℕ) := route B [1,2,3,4,5] (openSampleW B)
theorem openSample_run (B : ℕ) (val same k proof ctx : W) (h : (encodeTuple [val,same,k,proof,ctx]).length≤B) :
    (openSample B).M.run (encodeTuple [val,same,k,proof,ctx]) = PMF.pure (val++encodeTuple [same,k,proof,ctx]) := by
  rw [openSample,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[val,same,k,proof,ctx]) := (field_len _ x hx).trans h
  have hval := len val (by simp)
  have hsame := len same (by simp)
  have hk := len k (by simp)
  have hproof := len proof (by simp)
  have hctx := len ctx (by simp)
  simp (config:={decide:=true}) [openSampleW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hval,List.take_of_length_le hsame,List.take_of_length_le hk,List.take_of_length_le hproof,List.take_of_length_le hctx]

theorem openSample_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => openSample b) := by
  intro b hb
  simp only [openSample,openSampleW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def privateArgsW (B : ℕ) := tuple [tuple [lit [],tuple [lit [],field B 5,lit []],field B 3],field B 1,field B 2,field B 4,field B 5,field B 6,field B 7]
noncomputable def privateArgs (B : ℕ) := route B [1,2,3,4,5,6,7] (privateArgsW B)
theorem privateArgs_run (B : ℕ) (mark r tab same k proof ctx : W) (h : (encodeTuple [mark,r,tab,same,k,proof,ctx]).length≤B) :
    (privateArgs B).M.run (encodeTuple [mark,r,tab,same,k,proof,ctx]) = PMF.pure (encodeTuple [encodeTuple [[],encodeTuple [[],k,[]],tab],mark,r,same,k,proof,ctx]) := by
  rw [privateArgs,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[mark,r,tab,same,k,proof,ctx]) := (field_len _ x hx).trans h
  have hmark := len mark (by simp)
  have hr := len r (by simp)
  have htab := len tab (by simp)
  have hsame := len same (by simp)
  have hk := len k (by simp)
  have hproof := len proof (by simp)
  have hctx := len ctx (by simp)
  simp (config:={decide:=true}) [privateArgsW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hmark,List.take_of_length_le hr,List.take_of_length_le htab,List.take_of_length_le hsame,List.take_of_length_le hk,List.take_of_length_le hproof,List.take_of_length_le hctx]

theorem privateArgs_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => privateArgs b) := by
  intro b hb
  simp only [privateArgs,privateArgsW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def openPrivateW (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4,field B 5,field B 6,field B 7])
noncomputable def openPrivate (B : ℕ) := route B [1,2,3,4,5,6,7] (openPrivateW B)
theorem openPrivate_run (B : ℕ) (v mark r same k proof ctx : W) (h : (encodeTuple [v,mark,r,same,k,proof,ctx]).length≤B) :
    (openPrivate B).M.run (encodeTuple [v,mark,r,same,k,proof,ctx]) = PMF.pure (v++encodeTuple [mark,r,same,k,proof,ctx]) := by
  rw [openPrivate,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[v,mark,r,same,k,proof,ctx]) := (field_len _ x hx).trans h
  have hv := len v (by simp)
  have hmark := len mark (by simp)
  have hr := len r (by simp)
  have hsame := len same (by simp)
  have hk := len k (by simp)
  have hproof := len proof (by simp)
  have hctx := len ctx (by simp)
  simp (config:={decide:=true}) [openPrivateW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hv,List.take_of_length_le hmark,List.take_of_length_le hr,List.take_of_length_le hsame,List.take_of_length_le hk,List.take_of_length_le hproof,List.take_of_length_le hctx]

theorem openPrivate_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => openPrivate b) := by
  intro b hb
  simp only [openPrivate,openPrivateW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

variable (P : Certified.Params)
def rowWord (w : BLSAggregateWire.Wire P) := encodeTuple [w.key,BLSAggregateRow.coeff P w.mask,
  BLSAggregateRow.coeff P w.popMask,w.proof,[w.honest],[w.marked]]
def collectW (pop : Bool) (B : ℕ) :=
  let scalar := fun r => BLSNormalize.digits r 0 (AdditivePad.width P.val.q)
  tuple [tuple [field B 7,scalar 5,scalar 2,if pop then field B 8 else lit (P.val.g1 0),field B 6,field B 4],field B 9,field B 3]
noncomputable def collect (pop : Bool) (B : ℕ) := route B [1,2,3,4,5,6,7,8,9] (collectW P pop B)
theorem collect_run (pop same : Bool) (B : ℕ) (e j : Entry P) (tab k proof ctx : W)
    (h : (encodeTuple [[j.1],(BLSPrivateLookup.wire P j).2,tab,[e.1],(BLSPrivateLookup.wire P e).2,[same],k,proof,ctx]).length≤B) :
    (collect P pop B).M.run (encodeTuple [[j.1],(BLSPrivateLookup.wire P j).2,tab,[e.1],(BLSPrivateLookup.wire P e).2,[same],k,proof,ctx]) =
      PMF.pure (encodeTuple [rowWord P ⟨same,e.1,k,BLSAggregateAccepted.field P e.2,BLSAggregateAccepted.field P j.2,
        if pop then proof else P.val.g1 0⟩,ctx,tab]) := by
  rw [collect,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (z : W) (hz : z∈[[j.1],(BLSPrivateLookup.wire P j).2,tab,[e.1],(BLSPrivateLookup.wire P e).2,[same],k,proof,ctx]) := (field_len _ z hz).trans h
  have ht := len tab (by simp)
  have hk := len k (by simp)
  have hp := len proof (by simp)
  have hc := len ctx (by simp)
  have hm := len [e.1] (by simp)
  have hs := len [same] (by simp)
  cases pop <;> simp (config:={decide:=true}) [collectW,rowWord,BLSAggregateRow.coeff,BLSAggregateAccepted.asScalar,BLSPrivateLookup.wire,
    AdditivePad.word,BLSEntryMachine.widthOf,BLSNormalize.digits_value,ModArith.toBits_lt_val (e.2.isLt.trans Nat.lt_log2_self),
    ModArith.toBits_lt_val (j.2.isLt.trans Nat.lt_log2_self),value_tuple,field,slice,lit,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le ht,List.take_of_length_le hk,List.take_of_length_le hp,List.take_of_length_le hc,List.take_of_length_le hm,List.take_of_length_le hs]

noncomputable def possess (pop : Bool) (Q t L N B : ℕ) :=
  chain (openSample B) fun C => carry (privateArgs C) (fun _ => BLSRecognizedLookup.lookup P Q t (BLSAggregateIndex.width P L) N)
    (fun D => chain (openPrivate D) (collect P pop))
noncomputable def both (pop : Bool) (Q t L N B : ℕ) :=
  carry (sampleArgs pop B) (BLSAggregateSample.machine P Q t (BLSAggregateIndex.width P L) N) (possess P pop Q t L N)
noncomputable def machine (pop : Bool) (Q t L N B : ℕ) :=
  carry (BLSAggregateReply.compareArg B) (fun _ => GQTape.compareWords (BLSSingleCapacity.k P))
    (fun C => chain (BLSAggregateReply.unbox C) (both P pop Q t L N))

variable {I : Type} [Fintype I] [DecidableEq I] (code : I ↪ ROM.Word)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
theorem private_law (pop same : Bool) (Q t L N B : ℕ) (e : Entry P) (k : Key P) (proof ctx : W)
    (st : BLSAggregateSample.Dict (I:=I) P) (len : ∀ i,(code i).length≤L) (hn : st.length≤N)
    (h : (encodeTuple [BLSAggregateSample.result P code e.1 e st,[same],k.val,proof,ctx]).length≤B) :
    (possess P pop Q t L N B).M.run (encodeTuple [BLSAggregateSample.result P code e.1 e st,[same],k.val,proof,ctx]) =
      (BLSAggregateSample.read (I:=I) P Q t (.inr k) st).map (fun z => encodeTuple [rowWord P ⟨same,e.1,k.val,
        BLSAggregateAccepted.field P e.2,BLSAggregateAccepted.field P z.1.2,if pop then proof else P.val.g1 0⟩,ctx,BLSAggregateSample.table P code z.2]) := by
  apply pure_chain _ _ _ _ ((openSample_run _ _ _ _ _ _ h).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
  intro h₁
  rw [←PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ _ (privateArgs_run _ _ _ _ _ _ _ _ h₁) _ (fun z => BLSAggregateSample.result P code z.1.1 z.1 z.2)
  · intro _;exact BLSAggregateIndex.access P code Q t L N len (.inr k) st hn
  · rintro ⟨j,st'⟩ _ h₂
    apply pure_chain _ _ _ _ ((openPrivate_run _ _ _ _ _ _ _ _ h₂).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
    intro h₃
    exact collect_run P pop same _ e j _ _ _ _ h₃

theorem growth (Q t : ℕ) (j : Idx P I) (st : BLSAggregateSample.Dict (I:=I) P) (z)
    (h : z∈(BLSAggregateSample.read P Q t j st).support) : z.2.length ≤ st.length+1 := by
  rcases (RandomOracle.mem_support_memoize_iff ..).mp h with ⟨_,he⟩|⟨_,_,he⟩ <;> rw [he] <;> simp

theorem sample_growth (pop : Bool) (Q t : ℕ) (k : Key P) (i : I) (st : BLSAggregateSample.Dict (I:=I) P) (z)
    (h : z∈(ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (sample P pop k i) st).support) : z.2.length ≤ st.length+2 := by
  simp only [sample,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,PMF.mem_support_bind_iff,PMF.support_pure,Set.mem_singleton_iff] at h
  obtain ⟨r,hr,j,hj,rfl⟩ := h
  exact (growth P Q t _ _ _ hj).trans (Nat.succ_le_succ (growth P Q t _ _ _ hr))

theorem sample_run (pop : Bool) (Q t L N B : ℕ) (k : Key P) (i : I) (st : BLSAggregateSample.Dict (I:=I) P)
    (len : ∀ i,(code i).length≤L) (hn : st.length<N)
    (h : (encodeTuple [BLSAggregateReply.markIndex (code i),BLSAggregateReply.maskIndex pop k.val (code i),BLSAggregateSample.table P code st]).length≤B) :
    (BLSAggregateSample.machine P Q t (BLSAggregateIndex.width P L) N B).M.run
      (encodeTuple [BLSAggregateReply.markIndex (code i),BLSAggregateReply.maskIndex pop k.val (code i),BLSAggregateSample.table P code st]) =
      (ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (sample P pop k i) st).map
        (fun z => BLSAggregateSample.result P code z.1.1 z.1 z.2) := by
  have eq : BLSAggregateReply.maskIndex pop k.val (code i)=BLSAggregateSample.tag P code (.inl ((if pop then none else some k),i)) := by cases pop <;> rfl
  rw [eq] at h ⊢
  exact BLSAggregateSample.sample_law P code Q t L N B pop k i st len hn h

theorem run (pop : Bool) (Q t L N B : ℕ) (pk k : Key P) (i : I) (proof ctx : W)
    (st : BLSAggregateSample.Dict (I:=I) P) (len : ∀ i,(code i).length≤L) (hn : st.length+2≤N)
    (h : (encodeTuple [k.val,code i,pk.val,proof,ctx,BLSAggregateSample.table P code st]).length≤B) :
    (machine P pop Q t L N B).M.run (encodeTuple [k.val,code i,pk.val,proof,ctx,BLSAggregateSample.table P code st]) =
      (BLSAggregateAdaptiveFold.load P (BLSBoundedReduction.entries P Q t) pop pk ((k,i),proof) st).map
        (fun z => encodeTuple [rowWord P z.1,ctx,BLSAggregateSample.table P code z.2]) := by
  let same := decide (k.val=pk.val)
  apply pure_carry _ _ _ _ _ (encodeTuple [[same]]) _ (BLSAggregateReply.compareArg_run _ _ _ _ _ _ _ h)
  · intro _;exact GQTape.compare_run _ _ _ (BLSAggregateIndex.key_len P k).le (BLSAggregateIndex.key_len P pk).le
  · intro h₁
    apply pure_chain _ _ _ _ ((BLSAggregateReply.unbox_run _ _ _ _ _ _ _ h₁).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
    intro h₂
    let F := ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (sample P pop k i) st
    simp only [BLSAggregateAdaptiveFold.load,loadRow,popSample,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure,PMF.bind_bind,PMF.pure_bind,PMF.map_bind,PMF.pure_map]
    unfold both
    apply carry_run _ (BLSAggregateSample.machine P Q t (BLSAggregateIndex.width P L) N) (possess P pop Q t L N) _ _ _ (sampleArgs_run pop _ _ _ _ _ _ _ h₂) F (fun z => BLSAggregateSample.result P code z.1.1 z.1 z.2)
    · intro h₃
      exact sample_run P code pop Q t L N _ k i st len (by omega) ((field_len _ _ List.mem_cons_self).trans h₃)
    · rintro ⟨e,st'⟩ hz h₃
      have hlen := sample_growth P pop Q t k i st _ hz
      exact (private_law P code pop same Q t L N _ e k proof ctx st' len (hlen.trans hn) h₃).trans (PMF.bind_pure_comp ..).symm
end Foundations.BLSAggregateLoadRow
