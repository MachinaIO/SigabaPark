import Definitions.Def_Foundations_BLSAggregateLoadCost
import Definitions.Def_Foundations_BLSAggregateRowStep
import Definitions.Def_Foundations_BLSAggregateReplyCost
import Definitions.Def_Foundations_BLSAggregateRecoverCost
/-! # Cost of adaptive table reads, correction, and multiplicity update -/
namespace Foundations.BLSAggregateRowCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing BLSArithmetic ShamirRoot MerkleBounds
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter BLSRouteCost
open BLSAggregateFoldCostBase BLSAggregateLoadCost
theorem select (pop : Bool) : C (fun i b => BLSAggregateRow.choose i.p pop b) := by
  intro b hb
  have hw := digits
  cases pop <;> simp only [BLSAggregateRow.choose,BLSAggregateRow.chooseW,BLSAggregateRow.coeff,AdditivePad.word,length_toBits,
    route,tuple,framed,lit,cat,test,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem firstArgs : C (fun i b => BLSAggregateRow.firstArgs i.p b) := by
  intro b hb
  have w : P (fun i => i.p.val.q.log2+1) := width
  have h₂ := BLSAggregateFoldCostBase.norm 2
  have h₄ := BLSAggregateFoldCostBase.norm 4
  simp only [BLSAggregateRow.firstArgs,BLSAggregateRow.firstW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem lastArgs : C (fun i b => BLSAggregateRow.lastArgs i.p b) := by
  intro b hb
  have w : P (fun i => i.p.val.q.log2+1) := width
  have h₂ := BLSAggregateFoldCostBase.norm 2
  have h₁ := BLSAggregateFoldCostBase.norm 1
  simp only [BLSAggregateRow.lastArgs,BLSAggregateRow.lastW,BLSAggregateRow.bits,length_toBits,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem correction (pop : Bool) : C (fun i b => BLSAggregateRow.machine i.p i.transfer pop b) := by
  have transfer : C (fun i _ => BLSVerifyMachine.evaluator i.transfer.machine) := fun _ _ => linear (by intro i;change i.transfer.machine.cost ≤ size i+1;unfold size;omega)
  have sub : C (fun i _ => BLSVerifyMachine.evaluator (AdditivePad.machine i.p.val.q true)) := fun _ _ =>
    ((const _).mul ((digits.add (const 1)).pow 4)).of_le (fun i => AdditivePad.cost i.p.val.q true)
  have sc : C (fun i _ => BLSAggregateRecover.scalar i.p) := fun _ _ => scalar
  have l := chainP lastArgs (admission (S:=fun _ w => w≠[]) (fun _ => BLSFuelMachine.nonempty) (const BLSFuelMachine.nonempty.machine.cost) sc)
  exact chainP (firstP transfer) (chainP (select pop) (chainP (firstP sub) (chainP firstArgs (chainP (firstP sc) l))))
theorem counted (pop : Bool) : C (fun i b => BLSAggregateCountRow.machine i.p i.transfer pop b) := by
  have prep : C (fun _ b => BLSAggregateCountRow.prepare b) := by
    intro b hb
    simp only [BLSAggregateCountRow.prepare,BLSAggregateCountRow.writer,route,tuple,framed,lit,cat,test,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  exact chainP prep (firstP (correction pop))
theorem step (pop : Bool) : C (fun i b => BLSAggregateRowStep.machine i.p i.transfer pop i.Q i.t i.L i.N b) :=
  chainP (load pop) (chainP BLSAggregateRowStep.openRow_bound (chainP BLSAggregateRowStep.reorder_bound (firstP (counted pop))))
end Foundations.BLSAggregateRowCost
