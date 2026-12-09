import Definitions.Def_Foundations_BLSAggregateFoldCostBase
import Definitions.Def_Foundations_BLSAggregateLoadRow
/-! # Cost of adaptive table reads, correction, and multiplicity update -/
namespace Foundations.BLSAggregateLoadCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing BLSArithmetic ShamirRoot MerkleBounds
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter BLSRouteCost
open BLSAggregateFoldCostBase
theorem collect (pop : Bool) : C (fun i b => BLSAggregateLoadRow.collect i.p pop b) := by
  intro b hb
  have dg (r : Fin 40) : P (fun i => (BLSNormalize.digits r 0 (AdditivePad.width i.p.val.q)).bound) :=
    ((const 1).add (digits.mul (((const 0).add digits).add (const 10)))).of_le fun i => BLSNormalize.digits_bound ..
  have d₅ := dg 5
  have d₂ := dg 2
  have h₀ := zero
  cases pop <;> simp only [BLSAggregateLoadRow.collect,BLSAggregateLoadRow.collectW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem load (pop : Bool) : C (fun i b => BLSAggregateLoadRow.machine i.p pop i.Q i.t i.L i.N b) := by
  have look : C (fun i _ => BLSRecognizedLookup.lookup i.p i.Q i.t (BLSAggregateIndex.width i.p i.L) i.N) := lift (f:=fun i _ => BLSRecognizedLookup.lookup i.p i.Q i.t (BLSAggregateIndex.width i.p i.L) i.N) BLSAggregateReplyCost.lookup
  have cmp : C (fun i _ => GQTape.compareWords (BLSSingleCapacity.k i.p)) := lift (f:=fun i _ => GQTape.compareWords (BLSSingleCapacity.k i.p)) BLSAggregateReplyCost.cmp
  have sample : C (fun i b => BLSAggregateSample.machine i.p i.Q i.t (BLSAggregateIndex.width i.p i.L) i.N b) := lift (f:=fun i b => BLSAggregateSample.machine i.p i.Q i.t (BLSAggregateIndex.width i.p i.L) i.N b) BLSAggregateReplyCost.sample
  have last := chainP (z:=size) BLSAggregateLoadRow.openPrivate_bound (collect pop)
  have pr := chainP BLSAggregateLoadRow.openSample_bound (chainP BLSAggregateLoadRow.privateArgs_bound (chainP (firstP look) last))
  exact chainP BLSAggregateReply.compareArg_bound (chainP (firstP cmp) (chainP BLSAggregateReply.unbox_bound
    (chainP (BLSAggregateLoadRow.sampleArgs_bound pop) (chainP (firstP sample) pr))))
end Foundations.BLSAggregateLoadCost
