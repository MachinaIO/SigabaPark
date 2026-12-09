import Definitions.Def_Foundations_BLSAggregateFrame
/-! # Polynomial cost of strict variable-width aggregate frame validation -/
namespace Foundations.BLSAggregateFrameCost
open SigabaNeo SigabaNeo.Tape.Prog Cslib GlueP ElGamalM ShamirRoot MerkleBounds
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter BLSRouteCost BLSAggregateFrame
variable {ι : Type} {z : ι → ℕ}
theorem reader : Controlled z (fun _ b => read b) := by
  intro b hb
  have hw : Poly z (fun i => (extractW (b i)).bound) := by
    simp only [extractW,tuple,cat,framed,lit,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have hc := ((const (2^0+1)).mul hw).of_le (fun i => (extractW (b i)).count 0)
  have hd : Poly z (fun i => (body (b i)).pcount) := by
    simp only [body,pcount,pcount_rdN]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact ((const (GGMHM.KM+6*3^42*65*241)).mul (((hb.add hd).add (const 2)).pow 2)).of_le
    (fun i => GlueP.cost_boundedM_le _ (flags (b i)).1 (b i))
theorem select : Controlled z (fun _ b => BLSAggregateFrame.select b) := by
  intro b hb
  simp only [BLSAggregateFrame.select,selectW,route,tuple,cat,test,framed,lit,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem uniform : Controlled z (fun _ b => machine b) := by
  intro b hb
  have hc := GQCost.cmp_bound (((const 3).mul hb).add (const 1))
  have hf := GQExtractCost.carry (a:=fun i => GQTape.compareWords (3*b i+1)) (reader b hb) hc
  exact GQCost.sqStage (reader b hb) (GQCost.sqStage hf (select _ hf))
end Foundations.BLSAggregateFrameCost
