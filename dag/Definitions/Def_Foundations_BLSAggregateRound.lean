import Definitions.Def_Foundations_BLSAggregateRowStep
import Definitions.Def_Foundations_BLSAggregateFrame
import Definitions.Def_Foundations_BLSAggregatePublic
/-! # Streaming native aggregate verifier-output row iteration -/
namespace Foundations.BLSAggregateRound
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSAggregateROM BLSRecognition
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter BLSAggregateClient
open BLSAggregateSetup (view state)
abbrev W := List Bool
def layout (ks ms pk sig acc cnt tab : W) := encodeTuple [ks,ms,pk,sig,acc,cnt,tab]

def gateW (B : ℕ) := tuple [field B 1,tuple [field B 1,field B 2,field B 3,field B 4,field B 5,field B 6,field B 7],tuple [field B 1,field B 2,field B 3,field B 4,field B 5,field B 6,field B 7]]
noncomputable def gate (B : ℕ) := route B [1,2,3,4,5,6,7] (gateW B)
theorem gate_run (B : ℕ) (ks ms pk sig acc cnt tab : W) (h : (encodeTuple [ks,ms,pk,sig,acc,cnt,tab]).length≤B) :
    (gate B).M.run (encodeTuple [ks,ms,pk,sig,acc,cnt,tab]) = PMF.pure (encodeTuple [ks,layout ks ms pk sig acc cnt tab,layout ks ms pk sig acc cnt tab]) := by
  rw [gate,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[ks,ms,pk,sig,acc,cnt,tab]) := (field_len _ x hx).trans h
  have hks := len ks (by simp)
  have hms := len ms (by simp)
  have hpk := len pk (by simp)
  have hsig := len sig (by simp)
  have hacc := len acc (by simp)
  have hcnt := len cnt (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [gateW,layout,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hks,List.take_of_length_le hms,List.take_of_length_le hpk,List.take_of_length_le hsig,List.take_of_length_le hacc,List.take_of_length_le hcnt,List.take_of_length_le htab]

theorem gate_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => gate b) := by
  intro b hb
  simp only [gate,gateW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def swapW (B : ℕ) := tuple [field B 2,field B 1,field B 3,field B 4,field B 5,field B 6,field B 7]
noncomputable def swap (B : ℕ) := route B [1,2,3,4,5,6,7] (swapW B)
theorem swap_run (B : ℕ) (key ms pk sig acc cnt tab : W) (h : (encodeTuple [key,ms,pk,sig,acc,cnt,tab]).length≤B) :
    (swap B).M.run (encodeTuple [key,ms,pk,sig,acc,cnt,tab]) = PMF.pure (encodeTuple [ms,key,pk,sig,acc,cnt,tab]) := by
  rw [swap,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[key,ms,pk,sig,acc,cnt,tab]) := (field_len _ x hx).trans h
  have hkey := len key (by simp)
  have hms := len ms (by simp)
  have hpk := len pk (by simp)
  have hsig := len sig (by simp)
  have hacc := len acc (by simp)
  have hcnt := len cnt (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [swapW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hkey,List.take_of_length_le hms,List.take_of_length_le hpk,List.take_of_length_le hsig,List.take_of_length_le hacc,List.take_of_length_le hcnt,List.take_of_length_le htab]

theorem swap_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => swap b) := by
  intro b hb
  simp only [swap,swapW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def mergeW (B : ℕ) := cat (field B 2) (cat (field B 1) (tuple [field B 3,field B 4,field B 5,field B 6,field B 7]))
noncomputable def merge (B : ℕ) := route B [1,2,3,4,5,6,7] (mergeW B)
theorem merge_run (B : ℕ) (msg key pk sig acc cnt tab : W) (h : (encodeTuple [msg,key,pk,sig,acc,cnt,tab]).length≤B) :
    (merge B).M.run (encodeTuple [msg,key,pk,sig,acc,cnt,tab]) = PMF.pure (key++(msg++encodeTuple [pk,sig,acc,cnt,tab])) := by
  rw [merge,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[msg,key,pk,sig,acc,cnt,tab]) := (field_len _ x hx).trans h
  have hmsg := len msg (by simp)
  have hkey := len key (by simp)
  have hpk := len pk (by simp)
  have hsig := len sig (by simp)
  have hacc := len acc (by simp)
  have hcnt := len cnt (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [mergeW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hmsg,List.take_of_length_le hkey,List.take_of_length_le hpk,List.take_of_length_le hsig,List.take_of_length_le hacc,List.take_of_length_le hcnt,List.take_of_length_le htab]

theorem merge_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => merge b) := by
  intro b hb
  simp only [merge,mergeW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def parseArgsW (B : ℕ) := tuple [tuple [field B 1,field B 3],field B 5,tuple [field B 7,field B 8,tuple [field B 2,field B 4,field B 5,field B 6]],field B 9]
noncomputable def parseArgs (B : ℕ) := route B [1,2,3,4,5,6,7,8,9] (parseArgsW B)
theorem parseArgs_run (B : ℕ) (k ks m ms pk sig acc cnt tab : W) (h : (encodeTuple [k,ks,m,ms,pk,sig,acc,cnt,tab]).length≤B) :
    (parseArgs B).M.run (encodeTuple [k,ks,m,ms,pk,sig,acc,cnt,tab]) = PMF.pure (encodeTuple [encodeTuple [k,m],pk,encodeTuple [acc,cnt,encodeTuple [ks,ms,pk,sig]],tab]) := by
  rw [parseArgs,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[k,ks,m,ms,pk,sig,acc,cnt,tab]) := (field_len _ x hx).trans h
  have hk := len k (by simp)
  have hks := len ks (by simp)
  have hm := len m (by simp)
  have hms := len ms (by simp)
  have hpk := len pk (by simp)
  have hsig := len sig (by simp)
  have hacc := len acc (by simp)
  have hcnt := len cnt (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [parseArgsW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hks,List.take_of_length_le hm,List.take_of_length_le hms,List.take_of_length_le hpk,List.take_of_length_le hsig,List.take_of_length_le hacc,List.take_of_length_le hcnt,List.take_of_length_le htab]

theorem parseArgs_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => parseArgs b) := by
  intro b hb
  simp only [parseArgs,parseArgsW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def openParsedW (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4])
noncomputable def openParsed (B : ℕ) := route B [1,2,3,4] (openParsedW B)
theorem openParsed_run (B : ℕ) (val pk ctx tab : W) (h : (encodeTuple [val,pk,ctx,tab]).length≤B) :
    (openParsed B).M.run (encodeTuple [val,pk,ctx,tab]) = PMF.pure (val++encodeTuple [pk,ctx,tab]) := by
  rw [openParsed,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[val,pk,ctx,tab]) := (field_len _ x hx).trans h
  have hval := len val (by simp)
  have hpk := len pk (by simp)
  have hctx := len ctx (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [openParsedW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hval,List.take_of_length_le hpk,List.take_of_length_le hctx,List.take_of_length_le htab]

theorem openParsed_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => openParsed b) := by
  intro b hb
  simp only [openParsed,openParsedW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def orderW (B : ℕ) := tuple [field B 1,field B 3,field B 4,field B 2,field B 5,field B 6]
noncomputable def order (B : ℕ) := route B [1,2,3,4,5,6] (orderW B)
theorem order_run (B : ℕ) (k proof m pk ctx tab : W) (h : (encodeTuple [k,proof,m,pk,ctx,tab]).length≤B) :
    (order B).M.run (encodeTuple [k,proof,m,pk,ctx,tab]) = PMF.pure (encodeTuple [k,m,pk,proof,ctx,tab]) := by
  rw [order,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[k,proof,m,pk,ctx,tab]) := (field_len _ x hx).trans h
  have hk := len k (by simp)
  have hproof := len proof (by simp)
  have hm := len m (by simp)
  have hpk := len pk (by simp)
  have hctx := len ctx (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [orderW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hproof,List.take_of_length_le hm,List.take_of_length_le hpk,List.take_of_length_le hctx,List.take_of_length_le htab]

theorem order_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => order b) := by
  intro b hb
  simp only [order,orderW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def updateW (B : ℕ) := cat (field B 2) (cat (field B 1) (tuple [field B 3]))
noncomputable def update (B : ℕ) := route B [1,2,3] (updateW B)
theorem update_run (B : ℕ) (ans trail tab : W) (h : (encodeTuple [ans,trail,tab]).length≤B) :
    (update B).M.run (encodeTuple [ans,trail,tab]) = PMF.pure (trail++(ans++encodeTuple [tab])) := by
  rw [update,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[ans,trail,tab]) := (field_len _ x hx).trans h
  have hans := len ans (by simp)
  have htrail := len trail (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [updateW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hans,List.take_of_length_le htrail,List.take_of_length_le htab]

theorem update_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => update b) := by
  intro b hb
  simp only [update,updateW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ W)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
noncomputable def advance (pop : Bool) (Q t L N B : ℕ) :=
  chain (first B (BLSAggregateFrame.machine B)) fun C => carry (swap C) BLSAggregateFrame.machine fun D =>
    chain (merge D) fun E => carry (parseArgs E) (BLSAggregateRowParse.machine P code K R pop) fun F =>
      chain (openParsed F) fun G => chain (order G) fun H => chain (BLSAggregateRowStep.machine P T pop Q t L N H) update
noncomputable def machine (pop : Bool) (Q t L N B : ℕ) :=
  BLSAggregatePorts.gated BLSFuelMachine.nonempty gate (advance P code K R T pop Q t L N) B
def enc (pk : Key P) (ks ms : List W) (sig : W) (z : BLSAggregateAdaptiveFold.State (I:=I) P) :=
  layout (encodeTuple ks) (encodeTuple ms) pk.val sig z.2.1 (BLSAggregateCountRow.tokens z.2.2) (BLSAggregateSample.table P code z.1)
theorem idle (pop : Bool) (Q t L N B : ℕ) (pk : Key P) (sig : W) (st : BLSAggregateAdaptiveFold.State (I:=I) P)
    (h : (enc P code pk [] [] sig st).length≤B) :
    (machine P code K R T pop Q t L N B).M.run (enc P code pk [] [] sig st)=PMF.pure (enc P code pk [] [] sig st) := by
  obtain ⟨eq,_⟩ := BLSAggregatePorts.gated_law BLSFuelMachine.nonempty gate (advance P code K R T pop Q t L N) B
    _ _ _ _ (gate_run B _ _ _ _ _ _ _ h)
  exact eq.trans (if_neg (by simp [encodeTuple_nil]))
theorem join (a b c : List W) : encodeTuple a++(encodeTuple b++encodeTuple c)=encodeTuple (a++(b++c)) := by
  rw [BLSQuotaMachine.append_tuple,BLSQuotaMachine.append_tuple]
theorem run (pop : Bool) (Q t L N B : ℕ) (pk k : Key P) (i : I) (proof sig kw mw : W) (ks ms : List W)
    (z : BLSAggregateAdaptiveFold.State (I:=I) P) (len : ∀ i,(code i).length≤L) (hn : z.1.length+2≤N)
    (hr : BLSAggregateRowParse.output P code pop kw mw=encodeTuple [k.val,proof,code i])
    (h : (enc P code pk (kw::ks) (mw::ms) sig z).length≤B) :
    (machine P code K R T pop Q t L N B).M.run (enc P code pk (kw::ks) (mw::ms) sig z) =
      (BLSAggregateAdaptiveFold.step P (BLSBoundedReduction.entries P Q t) pop pk T ((k,i),proof) z).map
        (enc P code pk ks ms sig) := by
  obtain ⟨eq,h₀⟩ := BLSAggregatePorts.gated_law BLSFuelMachine.nonempty gate (advance P code K R T pop Q t L N) B
    _ _ _ _ (gate_run B _ _ _ _ _ _ _ h)
  apply eq.trans
  rw [if_pos (show encodeTuple (kw::ks)≠[] from by simp [encodeTuple_cons,ElGamalE.frame_ne_nil])]
  unfold advance
  apply pure_chain _ _ _ _ ((first_run _ _ _ _ h₀).trans (by rw [BLSAggregateFrame.cons _ _ _ ((field_len _ _ List.mem_cons_self).trans h₀),PMF.pure_map]))
  intro h₁
  apply pure_carry _ _ _ _ _ _ _ (swap_run _ _ _ _ _ _ _ _ h₁)
  · intro h₂
    exact BLSAggregateFrame.cons _ _ _ ((field_len _ _ List.mem_cons_self).trans h₂)
  · intro h₂
    apply pure_chain _ _ _ _ ((merge_run _ _ _ _ _ _ _ _ h₂).trans (congrArg PMF.pure (join ..)))
    intro h₃
    apply pure_carry _ _ _ _ _ _ _ (parseArgs_run _ _ _ _ _ _ _ _ _ _ h₃)
    · intro h₄
      exact (BLSAggregateRowParse.run P code K R pop kw mw _ ((field_len _ _ List.mem_cons_self).trans h₄)).trans (congrArg PMF.pure hr)
    · intro h₄
      apply pure_chain _ _ _ _ ((openParsed_run _ _ _ _ _ h₄).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
      intro h₅
      apply pure_chain _ _ _ _ (order_run _ _ _ _ _ _ _ h₅)
      intro h₆
      rw [←PMF.bind_pure_comp]
      apply map_chain _ _ _ _ _ (BLSAggregateRowStep.run P code T pop Q t L N _ pk k i proof _ z.2.1 z.2.2 z.1 len hn h₆)
      intro y _ h₇
      exact (update_run _ _ _ _ h₇).trans (congrArg PMF.pure (join ..))
end Foundations.BLSAggregateRound
