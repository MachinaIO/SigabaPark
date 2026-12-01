import Definitions.Def_Foundations_BLSNativeCost
import Definitions.Def_Foundations_BLSAggregateSample

/-! # Aggregate BLS challenge installation and shared-table initialization -/
namespace Foundations.BLSAggregateSetup
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSAggregateClient
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
abbrev W := List Bool
def view (pop : Bool) (pk proof : W) := if pop then encodeTuple [pk,proof] else pk
def state (x pk u v tok tab : W) := encodeTuple [x,pk,u,v,tok,tab]

def requestW (B : ℕ) := tuple [tuple [lit [],tuple [lit [],field B 1,lit []],field B 5],field B 1,field B 2,field B 3,field B 4]
noncomputable def request (B : ℕ) := route B [1,2,3,4,5] (requestW B)
theorem request_run (B : ℕ) (pk u v tok tab : W) (h : (encodeTuple [pk,u,v,tok,tab]).length≤B) :
    (request B).M.run (encodeTuple [pk,u,v,tok,tab]) = PMF.pure (encodeTuple [encodeTuple [[],encodeTuple [[],pk,[]],tab],pk,u,v,tok]) := by
  rw [request,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[pk,u,v,tok,tab]) := (field_len _ x hx).trans h
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [requestW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem request_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => request b) := by
  intro b hb
  simp only [request,requestW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def proofArgW (B : ℕ) := tuple [tuple [lit [false],field B 2,field B 5,field B 6],field B 3,field B 4,field B 5,field B 6,field B 7]
noncomputable def proofArg (B : ℕ) := route B [1,2,3,4,5,6,7] (proofArgW B)
theorem proofArg_run (B : ℕ) (m r tab pk u v tok : W) (h : (encodeTuple [m,r,tab,pk,u,v,tok]).length≤B) :
    (proofArg B).M.run (encodeTuple [m,r,tab,pk,u,v,tok]) = PMF.pure (encodeTuple [encodeTuple [[false],r,u,v],tab,pk,u,v,tok]) := by
  rw [proofArg,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[m,r,tab,pk,u,v,tok]) := (field_len _ x hx).trans h
  have hm := len m (by simp)
  have hr := len r (by simp)
  have htab := len tab (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  simp (config:={decide:=true}) [proofArgW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hm,List.take_of_length_le hr,List.take_of_length_le htab,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok]

theorem proofArg_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => proofArg b) := by
  intro b hb
  simp only [proofArg,proofArgW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def saveW (pop : Bool) (B : ℕ) := tuple [if pop then tuple [field B 3,field B 1] else field B 3,field B 3,field B 4,field B 5,field B 6,field B 2]
noncomputable def save (pop : Bool) (B : ℕ) := route B [1,2,3,4,5,6] (saveW pop B)
theorem save_run (pop : Bool) (B : ℕ) (proof tab pk u v tok : W) (h : (encodeTuple [proof,tab,pk,u,v,tok]).length≤B) :
    (save pop B).M.run (encodeTuple [proof,tab,pk,u,v,tok]) = PMF.pure (state (view pop pk proof) pk u v tok tab) := by
  rw [save,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[proof,tab,pk,u,v,tok]) := (field_len _ x hx).trans h
  have hproof := len proof (by simp)
  have htab := len tab (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  cases pop <;> simp (config:={decide:=true}) [saveW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hproof,List.take_of_length_le htab,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok]

theorem save_bound {ι : Type} {z : ι → ℕ} (pop : Bool) : BLSRouteCost.Controlled z (fun _ b => save pop b) := by
  intro b hb
  cases pop <;> simp only [save,saveW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

noncomputable def afterLookup (P : Certified.Params) (pop : Bool) (B : ℕ) :=
  chain (BLSQuotaPorts.openReply B) fun C =>
    carry (proofArg C) (BLSSourceReply.stage P false) (save pop)
noncomputable def setup (P : Certified.Params) (pop : Bool) (Q t L B : ℕ) :=
  carry (request B) (fun _ => BLSRecognizedLookup.lookup P Q t (BLSAggregateIndex.width P L) 0) (afterLookup P pop)
noncomputable def install (P : Certified.Params) (Q : ℕ) := BLSChallengeInstall.machine (BLSSingleCapacity.n P) (BLSSingleCapacity.k P) Q
noncomputable def machine (P : Certified.Params) (pop : Bool) (Q t L : ℕ) :=
  let M := install P Q
  M.andThenLin (setup P pop Q t L M.time).M

variable {I : Type} [DecidableEq I] (P : Certified.Params) (code : I ↪ ROM.Word)

theorem after_run (pop : Bool) (a b : Scalar P) (e : Entry P) (tab tok : W) (B : ℕ)
    (h : (encodeTuple [encodeTuple [[e.1],(BLSPrivateLookup.wire P e).2,tab],P.val.g2 a.val,P.val.g1 a.val,P.val.g1 b.val,tok]).length≤B) :
    (afterLookup P pop B).M.run (encodeTuple [encodeTuple [[e.1],(BLSPrivateLookup.wire P e).2,tab],P.val.g2 a.val,
      P.val.g1 a.val,P.val.g1 b.val,tok]) = PMF.pure (state
      (view pop (P.val.g2 a.val) (P.val.curve.encPoint (P.val.curve.smul e.2.val (BLSArithmetic.point P a.val))))
      (P.val.g2 a.val) (P.val.g1 a.val) (P.val.g1 b.val) tok tab) := by
  apply pure_chain _ _ _ _ ((BLSQuotaPorts.openReply_run _ _ _ _ _ _ h).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
  intro h₁
  apply pure_carry _ _ _ _ _ _ _ (proofArg_run _ _ _ _ _ _ _ _ h₁)
  · intro h₂
    exact BLSSourceReply.law P false false a b e.2 _ ((field_len _ _ List.mem_cons_self).trans h₂)
  · intro h₃
    exact save_run pop _ _ _ _ _ _ _ h₃

local instance : BEq (Idx P I) := instBEqOfDecidableEq

theorem run (pop : Bool) (Q t L : ℕ) (a b : Scalar P) (bound : ∀ i,(code i).length≤L) :
    (machine P pop Q t L).run (P.val.g1 a.val++P.val.g2 a.val++P.val.g1 b.val) =
      (ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t)
        (BLSAggregateClient.start P pop (key P a) (BLSArithmetic.point P a.val)) []).map
        (fun z => state z.1 (P.val.g2 a.val) (P.val.g1 a.val) (P.val.g1 b.val) (List.replicate Q true)
          (BLSAggregateSample.table P code z.2)) := by
  let pk := P.val.g2 a.val
  let u := P.val.g1 a.val
  let v := P.val.g1 b.val
  let tok := List.replicate Q true
  let D := BLSAggregateSample.read (I:=I) P Q t (.inr (key P a)) []
  have hi := BLSChallengeInstall.installed P Q a b
  have hb := MLoop.length_le_time_of_mem_run (install P Q) _ (encodeTuple [pk,u,v,tok,[]]) (by rw [show (install P Q).run _ = _ from hi];simp [pk,u,v,tok])
  rw [machine,Machine.run_andThenLin,show (install P Q).run _ = _ from hi,PMF.pure_bind]
  simp only [BLSAggregateClient.start,BLSAggregateClient.popSample,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure,PMF.bind_bind,PMF.pure_bind,PMF.map_bind,PMF.pure_map]
  apply carry_run _ _ _ _ _ _ (request_run _ _ _ _ _ _ hb) D (fun z => encodeTuple [[z.1.1],(BLSPrivateLookup.wire P z.1).2,BLSAggregateSample.table P code z.2])
  · intro _
    exact BLSAggregateIndex.access P code Q t L 0 bound (.inr (key P a)) [] le_rfl
  · rintro ⟨e,st⟩ _ h
    exact after_run P pop a b e (BLSAggregateSample.table P code st) tok _ h

end Foundations.BLSAggregateSetup
