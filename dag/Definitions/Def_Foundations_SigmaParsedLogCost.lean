import Definitions.Def_Foundations_SigmaParsedReplay

namespace Foundations.SigmaParsedReplayCost
open SigabaNeo Cslib SigmaBookBitmap RSAHashWires RSAHashStages ShamirRoot MerkleBounds GQTape
open GQCost (rt)
open SigmaBookBitmapCost (Arg size bankBound)
theorem logCost : Poly size (fun i => (logMachine i.A i.input i.g i.B i.h).cost) := by
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have x : Poly size (fun i => i.input.length) := linear (by intro i;unfold size;omega)
  have g : Poly size Arg.g := linear (by intro i;unfold size;omega)
  have b : Poly size Arg.B := linear (by intro i;unfold size;omega)
  have h : Poly size Arg.h := linear (by intro i;unfold size;omega)
  have n : Poly size (fun i => SigmaBookBitmap.cap i.g i.input) := ((MerkleBounds.const 2).mul (g.add x)).add (MerkleBounds.const 2)
  let l := fun i : Arg => [i.g,i.B*i.h]
  have data : Poly size (fun i => width (bytes (l i)) (l i) (bank i.B i.h)) :=
    (b.mul (((MerkleBounds.const 2).mul h).add (MerkleBounds.const 1))).of_le (fun _ => bankBound ..)
  have prepP : Poly size (fun i => (SigmaBookBitmap.prep i.g i.B i.h i.input).bound) := by
    apply rt
    all_goals simp only [assemble,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
    exact (b.mul (((MerkleBounds.const 2).mul h).add (MerkleBounds.const 1))).of_le (fun _ => bankBound ..)
  let m := fun i : Arg => (⟨i.A,SigmaBookBitmap.cap i.g i.input,i.B,i.h⟩ : IDCompiledCost.Arg)
  have source : Poly size (fun i => IDCompiledCost.size (m i)) := ((a.add n).add b).add h
  obtain ⟨V,e,hv⟩ := IDCompiledCost.compiled
  have pass := (((MerkleBounds.const V).mul ((source.add (MerkleBounds.const 1)).pow e))).of_le (fun i => hv (m i))
  have prepCost := prepP.of_le (fun i => Stage.cost (SigmaBookBitmap.prep i.g i.B i.h i.input))
  have log : Poly size (fun i => (logMachine i.A i.input i.g i.B i.h).cost) :=
    (((MerkleBounds.const 500000).mul prepCost).mul pass).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
  exact log
end Foundations.SigmaParsedReplayCost
