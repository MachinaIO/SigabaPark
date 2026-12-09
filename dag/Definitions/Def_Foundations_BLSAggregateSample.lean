import Definitions.Def_Foundations_BLSAggregateIndex
import Definitions.Def_Foundations_BLSQuotaRefinement
import Definitions.Def_Foundations_BLSRouteCost

/-! # Consecutive mark and mask reads through the aggregate BLS dictionary -/
namespace Foundations.BLSAggregateSample
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSAggregateClient
open BLSRecognition BLSQuotaMachine Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter
open ShamirRoot BLSRouteCost
abbrev W := List Bool

def startW (B : ℕ) := tuple [tuple [lit [],field B 1,field B 3],field B 2]
noncomputable def start (B : ℕ) := route B [1,2,3] (startW B)

theorem start_run (B : ℕ) (j l tab : W) (h : (encodeTuple [j,l,tab]).length≤B) :
    (start B).M.run (encodeTuple [j,l,tab]) = PMF.pure (encodeTuple [encodeTuple [[],j,tab],l]) := by
  rw [start,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[j,l,tab]) := (field_len _ x hx).trans h
  have hj := len j (by simp)
  have hl := len l (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [startW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hj,List.take_of_length_le hl,List.take_of_length_le htab]

def flatW (B : ℕ) := cat (field B 1) (tuple [field B 2])
noncomputable def flat (B : ℕ) := route B [1,2] (flatW B)

theorem flat_run (B : ℕ) (r u : W) (h : (encodeTuple [r,u]).length≤B) :
    (flat B).M.run (encodeTuple [r,u]) = PMF.pure (r++encodeTuple [u]) := by
  rw [flat,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[r,u]) := (field_len _ x hx).trans h
  have hr := len r (by simp)
  have hu := len u (by simp)
  simp (config:={decide:=true}) [flatW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hr,List.take_of_length_le hu]

def nextW (B : ℕ) := tuple [tuple [lit [],field B 4,field B 3],field B 1]
noncomputable def next (B : ℕ) := route B [1,2,3,4] (nextW B)

theorem next_run (B : ℕ) (m v tab l : W) (h : (encodeTuple [m,v,tab,l]).length≤B) :
    (next B).M.run (encodeTuple [m,v,tab,l]) = PMF.pure (encodeTuple [encodeTuple [[],l,tab],m]) := by
  rw [next,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[m,v,tab,l]) := (field_len _ x hx).trans h
  have hm := len m (by simp)
  have hv := len v (by simp)
  have htab := len tab (by simp)
  have hl := len l (by simp)
  simp (config:={decide:=true}) [nextW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hm,List.take_of_length_le hv,List.take_of_length_le htab,List.take_of_length_le hl]

def answerW (B : ℕ) := tuple [field B 4,field B 2,field B 3]
noncomputable def answer (B : ℕ) := route B [1,2,3,4] (answerW B)

theorem answer_run (B : ℕ) (m v tab firstMark : W) (h : (encodeTuple [m,v,tab,firstMark]).length≤B) :
    (answer B).M.run (encodeTuple [m,v,tab,firstMark]) = PMF.pure (encodeTuple [firstMark,v,tab]) := by
  rw [answer,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[m,v,tab,firstMark]) := (field_len _ x hx).trans h
  have hm := len m (by simp)
  have hv := len v (by simp)
  have htab := len tab (by simp)
  have hfirstMark := len firstMark (by simp)
  simp (config:={decide:=true}) [answerW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hm,List.take_of_length_le hv,List.take_of_length_le htab,List.take_of_length_le hfirstMark]

noncomputable def finish (B : ℕ) := chain (flat B) answer
noncomputable def second (P : Certified.Params) (Q t L N B : ℕ) :=
  chain (flat B) fun C => carry (next C) (fun _ => BLSRecognizedLookup.lookup P Q t L N) finish
noncomputable def machine (P : Certified.Params) (Q t L N B : ℕ) :=
  carry (start B) (fun _ => BLSRecognizedLookup.lookup P Q t L N) (second P Q t L N)

variable {I : Type} [DecidableEq I] (P : Certified.Params) (code : I ↪ ROM.Word)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
abbrev Dict := List (Idx P I × Entry P)

noncomputable def read (Q t : ℕ) := memoize (fun _ : Idx P I => BLSBoundedReduction.entries P Q t)
def tag := BLSAggregateIndex.index P code
def table (st : Dict (I:=I) P) := BLSQuotaMachine.table P (tag P code) st
def result (mark : Bool) (e : Entry P) (st : Dict (I:=I) P) :=
  encodeTuple [[mark],(BLSPrivateLookup.wire P e).2,table P code st]

theorem second_law (Q t L N B : ℕ) (j : Idx P I) (mark : Entry P) (st : Dict (I:=I) P)
    (len : ∀ i,(code i).length≤L) (hn : st.length≤N)
    (h : (encodeTuple [result P code mark.1 mark st,tag P code j]).length≤B) :
    (second P Q t (BLSAggregateIndex.width P L) N B).M.run
      (encodeTuple [result P code mark.1 mark st,tag P code j]) =
      (read (I:=I) P Q t j st).map fun z => result P code mark.1 z.1 z.2 := by
  apply pure_chain _ _ _ _ ((flat_run _ _ _ h).trans (congrArg PMF.pure (append_tuple ..)))
  intro h₁
  rw [←PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ _ (next_run _ _ _ _ _ h₁) _ (fun z => result P code z.1.1 z.1 z.2)
  · intro _;exact BLSAggregateIndex.access P code Q t L N len j st hn
  · rintro ⟨e,s⟩ _ h₂
    apply pure_chain _ _ _ _ ((flat_run _ _ _ h₂).trans (congrArg PMF.pure (append_tuple ..)))
    intro h₃
    exact answer_run _ _ _ _ _ h₃

theorem law (Q t L N B : ℕ) (firstKey secondKey : Idx P I) (st : Dict (I:=I) P)
    (len : ∀ i,(code i).length≤L) (hn : st.length<N)
    (h : (encodeTuple [tag P code firstKey,tag P code secondKey,table P code st]).length≤B) :
    (machine P Q t (BLSAggregateIndex.width P L) N B).M.run
      (encodeTuple [tag P code firstKey,tag P code secondKey,table P code st]) =
      (read (I:=I) P Q t firstKey st).bind fun z =>
        (read (I:=I) P Q t secondKey z.2).map fun y => result P code z.1.1 y.1 y.2 := by
  apply carry_run _ _ _ _ _ _ (start_run _ _ _ _ h) _ (fun z => result P code z.1.1 z.1 z.2)
  · intro _;exact BLSAggregateIndex.access P code Q t L N len firstKey st hn.le
  · rintro ⟨e,s⟩ hs h₁
    apply second_law P code Q t L N _ secondKey e s len _ h₁
    rcases (RandomOracle.mem_support_memoize_iff ..).mp hs with ⟨_,eq⟩|⟨_,_,eq⟩ <;>
      dsimp only at eq <;> rw [eq] <;> first | exact hn.le | exact hn

theorem sample_law [Fintype I] (Q t L N B : ℕ) (pop : Bool) (k : Key P) (i : I) (st : Dict (I:=I) P)
    (len : ∀ i,(code i).length≤L) (hn : st.length<N)
    (h : (encodeTuple [tag P code (.inl (none,i)),tag P code (.inl ((if pop then none else some k),i)),table P code st]).length≤B) :
    (machine P Q t (BLSAggregateIndex.width P L) N B).M.run
      (encodeTuple [tag P code (.inl (none,i)),tag P code (.inl ((if pop then none else some k),i)),table P code st]) =
      (ProbOracleComp.runWith (read (I:=I) P Q t) (sample P pop k i) st).map
        (fun z => result P code z.1.1 z.1 z.2) := by
  rw [law P code Q t L N B _ _ st len hn h]
  simp only [sample,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,
    PMF.map_bind,PMF.pure_map,PMF.bind_pure_comp,Function.comp_def]
  rfl

section Cost
open MerkleBounds
variable {ι : Type} {z : ι → ℕ}

theorem start_bound : Controlled z (fun _ b => start b) := by
  intro b hb
  simp only [start,startW,Cascade.PacketRoute.route,tuple,cat,framed,lit,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem flat_bound : Controlled z (fun _ b => flat b) := by
  intro b hb
  simp only [flat,flatW,Cascade.PacketRoute.route,tuple,cat,framed,lit,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem next_bound : Controlled z (fun _ b => next b) := by
  intro b hb
  simp only [next,nextW,Cascade.PacketRoute.route,tuple,cat,framed,lit,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem answer_bound : Controlled z (fun _ b => answer b) := by
  intro b hb
  simp only [answer,answerW,Cascade.PacketRoute.route,tuple,cat,framed,lit,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem uniform : ∃ K d : ℕ, ∀ x : BLSLookupCost.Args, ∀ B,
    (machine x.p x.Q x.t x.L x.N B).M.cost ≤ K*(BLSLookupCost.size x+B+1)^d := by
  let size (i : BLSLookupCost.Args × ℕ) := BLSLookupCost.size i.1+i.2
  have hp : Poly size (fun i => (BLSRecognizedLookup.lookup i.1.p i.1.Q i.1.t i.1.L i.1.N).bound) := by
    obtain ⟨K,d,h⟩ := BLSLookupCost.lookup_cost
    exact ⟨K,d,fun i => (h i.1).trans (by gcongr;unfold size;omega)⟩
  have h : Controlled size (fun i b => machine i.1.p i.1.Q i.1.t i.1.L i.1.N b) :=
    chainP start_bound (chainP (firstP (fun _ _ => hp)) (chainP flat_bound
      (chainP next_bound (chainP (firstP (fun _ _ => hp)) (chainP flat_bound answer_bound)))))
  obtain ⟨K,d,h⟩ := h Prod.snd (linear (by intro i;unfold size;omega))
  exact ⟨K,d,fun x b => (Stage.cost _).trans (h (x,b))⟩
end Cost

end Foundations.BLSAggregateSample
