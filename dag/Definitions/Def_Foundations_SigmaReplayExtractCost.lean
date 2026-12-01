import Definitions.Def_Foundations_SigmaReplayExtractTape

namespace Foundations.SigmaReplayExtractCost
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigmaReplayRecord SigmaReplayExtractTape GQTape ShamirRoot
open RSAHashWires RSAHashStages MerkleBounds GQCost GlueP GGMHM
structure Params where
  u : ℕ
  h : ℕ
  r : ℕ
  w : ℕ
  E : Machine
def size (p : Params) := p.u+p.h+p.r+p.w+p.E.cost
theorem uniform : ∃ K d : ℕ,∀ p : Params,(machine p.u p.h p.r p.w p.E).cost≤K*(size p+1)^d := by
  have u : Poly size Params.u := linear (by intro p;unfold size;omega)
  have h : Poly size Params.h := linear (by intro p;unfold size;omega)
  have r : Poly size Params.r := linear (by intro p;unfold size;omega)
  have w : Poly size Params.w := linear (by intro p;unfold size;omega)
  have E : Poly size (fun p => p.E.cost) := linear (by intro p;unfold size;omega)
  have pre : Poly size (fun p => (prepare p.u p.h p.r).cost) := by
    apply Poly.of_le _ (fun p : Params => cost_parseM_le [1,2,3,4,5,6,7,8] (shape (p.u+p.h+p.r+1)).1 (p.u+p.h+p.r+2) (bytes (lens p.u p.h p.r)))
    simp only [code,flags,pcount_frmL,pcount,lens,bytes,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  let n := fun p : Params => sizeReq p.u p.h p.r
  have nP : Poly size (fun p => n p) := by
    simp only [n,sizeReq,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have len : Poly size (fun p => bytes [1,n p]) := by
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have takeP : Poly size (fun p => (route [1,n p] (.reg 1)).bound) := by
    apply wire len
    simpa only [width,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using nP
  have tag : Poly size (fun p => (routeN p.w [] (.cat (.literal [true]) .input)).bound) := by
    apply wire w
    exact (MerkleBounds.const 1).add w
  have reject : Poly size (fun p => (no (n p) p.w).bound) := by
    apply wire len
    simpa only [width,List.length_cons,List.length_replicate] using w.add (MerkleBounds.const 1)
  have a : Poly size (fun p => (yes (n p) p.w p.E).bound) := sqStage takeP (sqStage E tag)
  exact (sqStage pre (GQExtractCost.branchP len a reject)).of_le (fun _ => Stage.cost _)
end Foundations.SigmaReplayExtractCost
