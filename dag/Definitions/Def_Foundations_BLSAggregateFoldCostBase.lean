import Definitions.Def_Foundations_BLSAggregateCostParams
import Definitions.Def_Foundations_BLSAggregateRecoverCost
namespace Foundations.BLSAggregateFoldCostBase
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing BLSArithmetic ShamirRoot MerkleBounds
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter BLSRouteCost
theorem curve : P (fun i => i.p.val.curve.width) :=
  linear (by intro i;unfold size BLSAggregateReplyCost.size BLSAggregateSetupCost.size;omega)
theorem width : P (fun i => BLSAggregateRecover.width i.p) :=
  linear (by intro i;unfold size BLSAggregateReplyCost.size BLSAggregateSetupCost.size BLSAggregateRecover.width BLSEntryMachine.widthOf;omega)
theorem scalar : P (fun i => (BLSAggregateRecover.scalar i.p).bound) :=
  linear (by intro i;unfold size BLSAggregateReplyCost.size BLSAggregateSetupCost.size BLSAggregateRecover.scalar;omega)
theorem digits : P (fun i => AdditivePad.width i.p.val.q) := linear (by intro i;unfold size;omega)
theorem norm (r : Fin 40) : P (fun i => (BLSNormalize.writer i.p.val.curve.width r).bound) := by
  obtain ⟨K,d,H⟩ := BLSAggregateRecoverCost.normalized r
  have s : P (fun i => BLSAggregateRecoverCost.size (i.p,0)) := (((const 0).add curve).add width).add scalar
  exact ((const K).mul ((s.add (const 1)).pow d)).of_le fun i => H (i.p,0)
theorem zero : P (fun i => (i.p.val.g1 0).length) :=
  (((const 2).mul curve).add (const 1)).of_le fun i => (CurvePoint.point_len i.p.val.curve (i.p.val.curve.smul 0 i.p.val.curve.gen)).le
end Foundations.BLSAggregateFoldCostBase
