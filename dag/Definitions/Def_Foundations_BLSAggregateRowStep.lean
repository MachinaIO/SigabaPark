import Definitions.Def_Foundations_BLSAggregateCountRow
import Definitions.Def_Foundations_BLSAggregateLoadRow
/-! # A native aggregate row update carrying table, correction, count, and continuation -/
namespace Foundations.BLSAggregateRowStep
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSAggregateROM BLSAggregateWire
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter BLSAggregateClient
open BLSAggregateSetup (view state)
abbrev W := List Bool

def openRowW (B : ℕ) := cat (field B 1) (cat (field B 2) (tuple [field B 3]))
noncomputable def openRow (B : ℕ) := route B [1,2,3] (openRowW B)
theorem openRow_run (B : ℕ) (row ctx tab : W) (h : (encodeTuple [row,ctx,tab]).length≤B) :
    (openRow B).M.run (encodeTuple [row,ctx,tab]) = PMF.pure (row++(ctx++encodeTuple [tab])) := by
  rw [openRow,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[row,ctx,tab]) := (field_len _ x hx).trans h
  have hrow := len row (by simp)
  have hctx := len ctx (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [openRowW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hrow,List.take_of_length_le hctx,List.take_of_length_le htab]

theorem openRow_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => openRow b) := by
  intro b hb
  simp only [openRow,openRowW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def reorderW (B : ℕ) := tuple [tuple [field B 1,field B 2,field B 3,field B 4,field B 7,field B 5,field B 6,field B 8],field B 9,field B 10]
noncomputable def reorder (B : ℕ) := route B [1,2,3,4,5,6,7,8,9,10] (reorderW B)
theorem reorder_run (B : ℕ) (k mask j proof same mark acc count trail tab : W) (h : (encodeTuple [k,mask,j,proof,same,mark,acc,count,trail,tab]).length≤B) :
    (reorder B).M.run (encodeTuple [k,mask,j,proof,same,mark,acc,count,trail,tab]) = PMF.pure (encodeTuple [encodeTuple [k,mask,j,proof,acc,same,mark,count],trail,tab]) := by
  rw [reorder,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[k,mask,j,proof,same,mark,acc,count,trail,tab]) := (field_len _ x hx).trans h
  have hk := len k (by simp)
  have hmask := len mask (by simp)
  have hj := len j (by simp)
  have hproof := len proof (by simp)
  have hsame := len same (by simp)
  have hmark := len mark (by simp)
  have hacc := len acc (by simp)
  have hcount := len count (by simp)
  have htrail := len trail (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [reorderW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hmask,List.take_of_length_le hj,List.take_of_length_le hproof,List.take_of_length_le hsame,List.take_of_length_le hmark,List.take_of_length_le hacc,List.take_of_length_le hcount,List.take_of_length_le htrail,List.take_of_length_le htab]

theorem reorder_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => reorder b) := by
  intro b hb
  simp only [reorder,reorderW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

variable (P : Certified.Params)
noncomputable def machine (T : Transfer P) (pop : Bool) (Q t L N B : ℕ) :=
  chain (BLSAggregateLoadRow.machine P pop Q t L N B) fun C =>
    chain (openRow C) fun D => chain (reorder D) fun H => first H (BLSAggregateCountRow.machine P T pop H)
variable {I : Type} [Fintype I] [DecidableEq I] (code : I ↪ W)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
def pack (trail : W) (z : BLSAggregateAdaptiveFold.State (I:=I) P) :=
  encodeTuple [encodeTuple [z.2.1,BLSAggregateCountRow.tokens z.2.2],trail,BLSAggregateSample.table P code z.1]
theorem run (T : Transfer P) (pop : Bool) (Q t L N B : ℕ) (pk k : Key P) (i : I) (proof trail acc : W) (n : ℕ)
    (st : BLSAggregateSample.Dict (I:=I) P) (len : ∀ i,(code i).length≤L) (hn : st.length+2≤N)
    (h : (encodeTuple [k.val,code i,pk.val,proof,encodeTuple [acc,BLSAggregateCountRow.tokens n,trail],BLSAggregateSample.table P code st]).length≤B) :
    (machine P T pop Q t L N B).M.run (encodeTuple [k.val,code i,pk.val,proof,encodeTuple [acc,BLSAggregateCountRow.tokens n,trail],BLSAggregateSample.table P code st]) =
      (BLSAggregateAdaptiveFold.step P (BLSBoundedReduction.entries P Q t) pop pk T ((k,i),proof) (st,acc,n)).map (pack P code trail) := by
  let ctx := encodeTuple [acc,BLSAggregateCountRow.tokens n,trail]
  let D := BLSAggregateAdaptiveFold.load P (BLSBoundedReduction.entries P Q t) pop pk ((k,i),proof) st
  simp only [BLSAggregateAdaptiveFold.step,PMF.map_bind,PMF.map_comp]
  apply map_chain _ _ _ D (fun z => encodeTuple [BLSAggregateLoadRow.rowWord P z.1,ctx,BLSAggregateSample.table P code z.2])
    (BLSAggregateLoadRow.run P code pop Q t L N B pk k i proof ctx st len hn h)
  rintro ⟨w,s⟩ _ h₁
  have append (a b c : List W) : encodeTuple a++(encodeTuple b++encodeTuple c)=encodeTuple (a++(b++c)) := by
    rw [BLSQuotaMachine.append_tuple,BLSQuotaMachine.append_tuple]
  apply pure_chain _ _ _ _ ((openRow_run _ _ _ _ h₁).trans (congrArg PMF.pure (append ..)))
  intro h₂
  apply pure_chain _ _ _ _ (reorder_run _ _ _ _ _ _ _ _ _ _ _ h₂)
  intro h₃
  rw [first_run _ _ _ _ h₃]
  have H := BLSAggregateCountRow.run P T pop _ w acc n ((field_len _ _ List.mem_cons_self).trans h₃)
  unfold BLSAggregateCountRow.packet at H
  dsimp only at *
  rw [H,PMF.map_comp]
  rfl
end Foundations.BLSAggregateRowStep
