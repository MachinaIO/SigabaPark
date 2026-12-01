import Definitions.Def_Foundations_BLSAggregatePost
import Definitions.Def_Foundations_BLSAggregateFoldCostBase
namespace Foundations.BLSAggregateUnframeCost
open SigabaNeo Cslib ROM Pairing ShamirRoot MerkleBounds Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter BLSRouteCost
open BLSAggregateRecover BLSAggregateRecoverCost in
theorem unmask : Controlled BLSAggregateRecoverCost.size (fun i b => BLSAggregateRecover.machine i.1 b) := by
  have hscale : Controlled size (fun i b => scaled i.1 b) := by
    intro b hb
    exact GQCost.sqStage (a:=fun i : Args => BLSAggregateRecover.scale i.1 (b i))
      (b:=fun i : Args => BLSAggregateRecover.scalar i.1) (scale b hb) fieldCurve
  have cu : Controlled size (fun i _ => BLSAggregateRecover.scalar i.1) := fun _ _ => fieldCurve
  have inv : Controlled size (fun i _ => BLSAggregateInverse.machine (width i.1) i.1.val.q) := fun _ _ => inverse
  have hu : Controlled size (fun i b => BLSAggregateRecover.unmask i.1 b) := chainP subtract (chainP (firstP cu) hscale)
  have h : Controlled size (fun i b => machine i.1 b) :=
    chainP openCount (chainP (firstP inv) (chainP unpack hu))
  exact h
open BLSAggregateFoldCostBase
theorem finalCurve : C (fun i b => BLSAggregateRecover.machine i.p b) := by
  intro b hb
  obtain ⟨K,d,h⟩ := unmask Prod.snd (linear (by intro i;unfold BLSAggregateRecoverCost.size;omega))
  have s : P (fun i => BLSAggregateRecoverCost.size (i.p,b i)) := ((hb.add curve).add width).add scalar
  exact ((const K).mul ((s.add (const 1)).pow d)).of_le fun i => h (i.p,b i)
theorem prepare : C (fun i b => BLSAggregateCountRecover.prepare i.p i.M b) := by
  intro b hb
  have hm : P Args.M := linear (by intro i;unfold size;omega)
  have w := width
  have hs := ((hm.add (const 1)).mul (((((const 2).mul w).add (const 0)).add hm).add (const 7))).of_le
    (fun i => BLSAggregateCountRecover.scan_bound (BLSAggregateRecover.width i.p) i.M 0)
  simp only [BLSAggregateCountRecover.prepare,BLSAggregateCountRecover.writer,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem unframe : C (fun i b => BLSAggregatePost.recoverStage i.p i.M b) :=
  chainP BLSAggregatePost.unframe_bound (chainP BLSAggregatePost.fr_bound (chainP prepare finalCurve))
theorem ready : C (fun i b => BLSAggregatePost.ready i.p b) := by
  intro b hb
  have hz := zero
  simp only [BLSAggregatePost.ready,BLSAggregatePost.readyW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
end Foundations.BLSAggregateUnframeCost
