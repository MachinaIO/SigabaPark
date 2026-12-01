import Definitions.Def_Foundations_BLSAggregateFoldMachine
import Definitions.Def_Foundations_BLSAggregateCountRecover
/-! # Aggregate terminal machine from original submitted bytes and final public state -/
namespace Foundations.BLSAggregatePost
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateSetup (view state)
open BLSAggregateParsedRows (Raw)
abbrev W := List Bool

def openOutW (B : ℕ) := cat (field B 1) (tuple [field B 3,field B 7])
noncomputable def openOut (B : ℕ) := route B [1,2,3,4,5,6,7] (openOutW B)
theorem openOut_run (B : ℕ) (w x pk u v tok tab : W) (h : (encodeTuple [w,x,pk,u,v,tok,tab]).length≤B) :
    (openOut B).M.run (encodeTuple [w,x,pk,u,v,tok,tab]) = PMF.pure (w++encodeTuple [pk,tab]) := by
  rw [openOut,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (hx : arg∈[w,x,pk,u,v,tok,tab]) := (field_len _ arg hx).trans h
  have hw := len w (by simp)
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [openOutW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hw,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem openOut_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => openOut b) := by
  intro b hb
  simp only [openOut,openOutW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def unframeW (B : ℕ) := field B 1
noncomputable def unframe (B : ℕ) := route B [1] (unframeW B)
theorem unframe_run (B : ℕ) (wrapped : W) (h : (encodeTuple [wrapped]).length≤B) :
    (unframe B).M.run (encodeTuple [wrapped]) = PMF.pure (wrapped) := by
  rw [unframe,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[wrapped]) := (field_len _ x hx).trans h
  have hwrapped := len wrapped (by simp)
  simp (config:={decide:=true}) [unframeW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hwrapped]

theorem unframe_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => unframe b) := by
  intro b hb
  simp only [unframe,unframeW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def frW (B : ℕ) := tuple [field B 6,field B 4,field B 5]
noncomputable def fr (B : ℕ) := route B [1,2,3,4,5,6,7] (frW B)
theorem fr_run (B : ℕ) (ks ms pk sig acc cnt tab : W) (h : (encodeTuple [ks,ms,pk,sig,acc,cnt,tab]).length≤B) :
    (fr B).M.run (encodeTuple [ks,ms,pk,sig,acc,cnt,tab]) = PMF.pure (encodeTuple [cnt,sig,acc]) := by
  rw [fr,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[ks,ms,pk,sig,acc,cnt,tab]) := (field_len _ x hx).trans h
  have hks := len ks (by simp)
  have hms := len ms (by simp)
  have hpk := len pk (by simp)
  have hsig := len sig (by simp)
  have hacc := len acc (by simp)
  have hcnt := len cnt (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [frW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hks,List.take_of_length_le hms,List.take_of_length_le hpk,List.take_of_length_le hsig,List.take_of_length_le hacc,List.take_of_length_le hcnt,List.take_of_length_le htab]

theorem fr_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => fr b) := by
  intro b hb
  simp only [fr,frW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

variable (P : Certified.Params)
def readyW (B : ℕ) := tuple [tuple [field B 1,field B 2,field B 4,field B 3,lit (P.val.g1 0),lit [],field B 5]]
noncomputable def ready (B : ℕ) := route B [1,2,3,4,5] (readyW P B)
theorem ready_run (B : ℕ) (ks ms sig pk tab : W) (h : (encodeTuple [ks,ms,sig,pk,tab]).length≤B) :
    (ready P B).M.run (encodeTuple [ks,ms,sig,pk,tab]) =
      PMF.pure (BLSAggregateRepeat.wrap (BLSAggregateRound.layout ks ms pk sig (P.val.g1 0) [] tab)) := by
  rw [ready,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (z : W) (hz : z∈[ks,ms,sig,pk,tab]) := (field_len _ z hz).trans h
  simp (config:={decide:=true}) [readyW,BLSAggregateRepeat.wrap,BLSAggregateRound.layout,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (len ks (by simp)),List.take_of_length_le (len ms (by simp)),List.take_of_length_le (len sig (by simp)),
    List.take_of_length_le (len pk (by simp)),List.take_of_length_le (len tab (by simp))]
variable {I : Type} [Fintype I] [DecidableEq I] (code : I ↪ W)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
noncomputable def recoverStage (M B : ℕ) :=
  chain (unframe B) fun F => chain (fr F) (BLSAggregateCountRecover.machine P M)
theorem endRun (M B d : ℕ) (ks ms pk sig acc tab : W) (hd : d≤M) (hq : M<P.val.q)
    (h : (encodeTuple [encodeTuple [ks,ms,pk,sig,acc,BLSAggregateCountRow.tokens d,tab]]).length≤B) :
    (recoverStage P M B).M.run (encodeTuple [encodeTuple [ks,ms,pk,sig,acc,BLSAggregateCountRow.tokens d,tab]]) =
      BLSAggregateUnmask.recover P d sig acc := by
  apply pure_chain (unframe B) _ _ _ (unframe_run _ _ h)
  intro h₁
  apply pure_chain (fr _) _ _ _ (fr_run _ _ _ _ _ _ _ _ h₁)
  exact BLSAggregateCountRecover.run P M _ d sig acc hd hq
noncomputable def foldStage (pop : Bool) (Q t L N V M : ℕ) :=
  chain (BLSVerifyMachine.evaluator (BLSAggregateFoldMachine.machine P code K R T pop Q t L N V M))
    (recoverStage P M)
noncomputable def prepareInput (term : Stage) (B : ℕ) :=
  chain (BLSQuotaPorts.openState B) fun C => chain (openOut C) fun D => chain (ready P D) fun _ => term
noncomputable def machine (pop : Bool) (Q t L N V M B : ℕ) :=
  prepareInput P (foldStage P code K R T pop Q t L N V M) B
theorem prefixLaw (term : Stage) (B : ℕ) (ks ms sig x pk u v tok tab : W)
    (h : (encodeTuple [encodeTuple [ks,ms,sig],state x pk u v tok tab]).length≤B) :
    (prepareInput P term B).M.run (encodeTuple [encodeTuple [ks,ms,sig],state x pk u v tok tab]) =
    term.M.run (BLSAggregateRepeat.wrap (BLSAggregateRound.layout ks ms pk sig (P.val.g1 0) [] tab)) := by
  apply pure_chain (BLSQuotaPorts.openState B) _ _ _ ((BLSQuotaPorts.openState_run _ _ _ h).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
  intro h₁
  apply pure_chain (openOut _) _ _ _ ((openOut_run _ _ _ _ _ _ _ _ h₁).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
  intro h₂
  apply pure_chain (ready P _) _ _ _ (ready_run P _ _ _ _ _ _ h₂)
  intro _
  rfl
theorem count (pop : Bool) (Q t : ℕ) (pk : Key P) (rs : List (BLSAggregateAccepted.Submitted P I))
    (s y : BLSAggregateAdaptiveFold.State (I:=I) P)
    (hy : y∈(BLSAggregateAdaptiveFold.fold P (BLSBoundedReduction.entries P Q t) pop pk T rs s).support) :
    y.2.2 ≤ s.2.2+rs.length := by
  induction rs generalizing s with
  | nil =>
    have eq : y=s := (PMF.mem_support_pure_iff ..).mp hy
    simp [eq]
  | cons r rs ih =>
    obtain ⟨j,hj,hy⟩ := (PMF.mem_support_bind_iff ..).mp hy
    have H := BLSAggregateFoldSpace.step P T pop Q t pk r s j hj
    have H' := ih j hy
    simp only [List.length_cons];omega
theorem foldLaw (pop : Bool) (Q t L N V M : ℕ) (pk : Key P) (sig : W) (rs : List (Raw P I))
    (z : BLSAggregateAdaptiveFold.State (I:=I) P) (len : ∀ i,(code i).length≤L) (hs : sig.length≤V)
    (h : BLSAggregateFoldMachine.Valid P code pop N V M M (rs,z)) (hm : z.2.2+rs.length≤M) (hq : M<P.val.q) :
    (foldStage P code K R T pop Q t L N V M).M.run (BLSAggregateRepeat.wrap (BLSAggregateFoldMachine.enc P code pk sig (rs,z))) =
      (BLSAggregateAdaptiveFold.fold P (BLSBoundedReduction.entries P Q t) pop pk T (rs.map Raw.row) z).bind
        fun out => BLSAggregateUnmask.recover P out.2.2 sig out.2.1 := by
  apply map_chain (BLSVerifyMachine.evaluator _) (recoverStage P M) _ _ _
    (BLSAggregateFoldMachine.run P code K R T pop Q t L N V M pk sig rs z len hs h)
  intro out hout fit
  have hc := count P T pop Q t pk (rs.map Raw.row) z out hout
  rw [List.length_map] at hc
  exact endRun P M _ out.2.2 _ _ _ sig _ _ (hc.trans hm) hq fit
end Foundations.BLSAggregatePost
