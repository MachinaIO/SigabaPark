import Definitions.Def_Foundations_OkamotoSessionPrice
namespace Foundations.OkamotoSessionOpenPrice
open SigabaNeo ShamirRoot MerkleBounds SigmaOrRawIndex SigmaOrRawClockRules
theorem front : Poly SigmaOrRawIndex.size (fun i => (OkamotoSessionDynamic.first i).bound) := by
  have n : Poly SigmaOrRawIndex.size Args.N := linear (by intro i;unfold SigmaOrRawIndex.size;omega)
  have t : Poly SigmaOrRawIndex.size Args.T := linear (by intro i;unfold SigmaOrRawIndex.size;omega)
  have b := bank.cost
  have cnt : Poly SigmaOrRawIndex.size (fun i => (SigmaOrRawCount.code (bank.gate i).bound i.T).pcount) :=
    ((MerkleBounds.const 1).add (t.mul (((MerkleBounds.const 10).mul (b.add (MerkleBounds.const 1))).add (MerkleBounds.const 10)))).of_le (fun _ => SigmaOrRawCount.count ..)
  have stage : Poly SigmaOrRawIndex.size (fun i => (SigmaOrRawCount.stage (bank.gate i).bound i.T).bound) := by
    simp only [SigmaOrRawCount.stage]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have ix : Poly SigmaOrRawIndex.size (fun i => (index i).bound) := ((MerkleBounds.const 500000).mul b).mul stage
  exact SigmaOrRawPairCost.pair n OkamotoSessionDynamic.supplied.cost (SigmaOrRawPairCost.pair n ix state.cost)

open OkamotoSessionPrice (Args size)
theorem opening : Poly OkamotoSessionPrice.size (fun i =>
    (OkamotoSessionOpen.machine i.P i.t i.cap (OkamotoSessionRetire.args i.N i.T)).cost) := by
  let a := fun i : OkamotoSessionPrice.Args => OkamotoSessionRetire.args i.N i.T
  have n : Poly OkamotoSessionPrice.size (fun i => SigmaOrRawIndex.size (a i)) := linear (by
    intro i; simp only [a,OkamotoSessionRetire.args,SigmaOrRawIndex.size,OkamotoSessionPrice.size,List.length_nil];omega)
  have t : Poly OkamotoSessionPrice.size (fun i => i.T) := linear (by intro i;unfold OkamotoSessionPrice.size;omega)
  let M := fun i : OkamotoSessionPrice.Args => (OkamotoSessionNonce.machine i.P i.t i.cap).M
  let run := fun i => OkamotoSessionDynamic.prepare (a i) (M i)
  let f := fun i => SigmaOrRawFields.fields.gate (run i).bound
  let g := fun i => SigmaOrRawOpen.stage (f i).bound (a i).T
  have start := substitute (z:=OkamotoSessionPrice.size) (sz:=SigmaOrRawIndex.size) _ a front n
  have pr := invoke (z:=OkamotoSessionPrice.size) (fun i => OkamotoSessionDynamic.first (a i)) M start OkamotoSessionPrice.nonce
  have fp := SigmaOrRawWireClock.eval (z:=OkamotoSessionPrice.size) SigmaOrRawFields.fields (fun i => (run i).bound) pr
  have gp := SigmaOrRawGateCost.finish (z:=OkamotoSessionPrice.size) (n:=fun i => (f i).bound) (t:=fun i => (a i).T) fp t
  exact stageCost (fun i => seq (run i) (seq (f i) (g i))) (GQCost.sqStage (a:=run) (b:=fun i => seq (f i) (g i)) pr
    (GQCost.sqStage (a:=f) (b:=g) fp gp))
theorem uniform : ∃ K d : ℕ,∀ i : OkamotoSessionPrice.Args,
    (OkamotoSessionOpen.machine i.P i.t i.cap (OkamotoSessionRetire.args i.N i.T)).cost +
      (OkamotoSessionRetire.handler i.P i.p i.N i.T i.cap).M.cost ≤K*(OkamotoSessionPrice.size i+1)^d :=
  opening.add OkamotoSessionPrice.retire
end Foundations.OkamotoSessionOpenPrice
