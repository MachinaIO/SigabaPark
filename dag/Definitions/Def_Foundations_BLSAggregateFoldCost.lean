import Definitions.Def_Foundations_BLSAggregateRoundCost
import Definitions.Def_Foundations_BLSAggregateFoldMachine
namespace Foundations.BLSAggregateFoldCost
open SigabaNeo Cslib ROM Pairing BLSArithmetic BLSRecognition ShamirRoot MerkleBounds Cascade.PacketChain BLSRouteCost
open BLSAggregateFoldCostBase
theorem cap : P (fun i => BLSAggregateFoldMachine.cap i.p i.L i.N i.V i.M) := by
  have hN : P (fun i => i.N) := linear (by intro i;unfold size BLSAggregateReplyCost.size;omega)
  have hL : P (fun i => i.L) := linear (by intro i;unfold size BLSAggregateReplyCost.size BLSAggregateSetupCost.size;omega)
  have hV : P Args.V := linear (by intro i;unfold size;omega)
  have hM : P Args.M := linear (by intro i;unfold size;omega)
  have c := curve
  have k := ((const 4).mul c).add (const 1)
  have n := ((const 2).mul c).add (const 1)
  have w : P (fun i => BLSEntryMachine.widthOf i.p.val.q) := width
  have sc : P (fun i => (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound) := BLSAggregateFoldCostBase.scalar
  simp only [BLSAggregateFoldMachine.cap,BLSAggregateFoldMachine.U,BLSSingleCapacity.n,BLSSingleCapacity.k,
    BLSRecognizedLookup.entryBound,BLSAggregateIndex.width]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
noncomputable def round (i : Args) (pop : Bool) :=
  BLSAggregateRoundCost.stage i pop (BLSAggregateFoldMachine.cap i.p i.L i.N i.V i.M)
noncomputable def repeated (i : Args) (pop : Bool) :=
  BLSAggregateRepeat.machine (round i pop).M (BLSAggregateFoldMachine.cap i.p i.L i.N i.V i.M) i.M
theorem cost (pop : Bool) : P (fun i => (repeated i pop).cost) := by
  obtain ⟨K,d,h⟩ := BLSAggregateRepeat.uniform
  have hr : P (fun i => (round i pop).M.cost) := (BLSAggregateRoundCost.bounded pop _ cap).of_le (fun i => (round i pop).cost)
  have hm : P Args.M := linear (by intro i;unfold size;omega)
  exact ((const K).mul ((((hr.add cap).add hm).add (const 1)).pow d)).of_le fun i => h _ _ _
end Foundations.BLSAggregateFoldCost
