import Definitions.Def_Foundations_SigmaReplayFrozen

namespace Foundations.SigmaReplayFrozenCost
open SigabaNeo Cslib GQTape ShamirRoot RSAHashWires RSAHashStages MerkleBounds GQCost SigmaReplayFrozen
structure Params extends SigmaReplayExtractCost.Params where
  g : ℕ
  n : ℕ
  Q : Machine
def size (p : Params) := SigmaReplayExtractCost.size p.toParams+p.g+p.n+p.Q.cost
theorem uniform : ∃ K d : ℕ,∀ p : Params,(stage p.g p.n p.u p.h p.r p.w p.Q p.E).M.cost≤K*(size p+1)^d := by
  have u : Poly size (fun p => p.u) := linear (by intro p;unfold size SigmaReplayExtractCost.size;omega)
  have h : Poly size (fun p => p.h) := linear (by intro p;unfold size SigmaReplayExtractCost.size;omega)
  have r : Poly size (fun p => p.r) := linear (by intro p;unfold size SigmaReplayExtractCost.size;omega)
  have g : Poly size Params.g := linear (by intro p;unfold size;omega)
  have n : Poly size Params.n := linear (by intro p;unfold size;omega)
  have q : Poly size (fun p => p.Q.cost) := linear (by intro p;unfold size;omega)
  have m : Poly size (fun p => recordLen p.u p.h p.r) := by
    simp only [recordLen,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have i : Poly size (fun p => bytes [p.g,p.n]) := by
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have input : Poly size (fun p => (route [p.g,p.n,p.n,p.h,p.h] inputs).bound) := by
    apply rt
    all_goals simp only [inputs,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨V,e,hv⟩ := SigmaParallel.uniform
  have both : Poly size (fun p => (SigmaParallel.parallel (bytes [p.g,p.n]) (bytes [p.g,p.n]) (recordLen p.u p.h p.r) (recordLen p.u p.h p.r) p.Q p.Q).M.cost) :=
    (((MerkleBounds.const V).mul (((((((i.add i).add m).add m).add q).add q).add (MerkleBounds.const 1)).pow e))).of_le
      (fun p => hv ⟨_,_,_,_,p.Q,p.Q⟩)
  have merge : Poly size (fun p => (route [recordLen p.u p.h p.r,recordLen p.u p.h p.r] (.cat (.reg 0) (.reg 1))).bound) := by
    apply rt
    all_goals simp only [width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨K,d,hk⟩ := SigmaReplayExtractCost.uniform
  have s : Poly size (fun p => SigmaReplayExtractCost.size p.toParams) := linear (by intro p;unfold size;omega)
  have ex := (((MerkleBounds.const K).mul ((s.add (MerkleBounds.const 1)).pow d))).of_le (fun p => hk p.toParams)
  have chain {a b : Params → Machine} (ha : Poly size (fun p => (a p).cost)) (hb : Poly size (fun p => (b p).cost)) :
      Poly size (fun p => ((a p).andThenLin (b p)).cost) :=
    (((MerkleBounds.const 500000).mul ha).mul hb).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
  exact chain (input.of_le (fun _ => Stage.cost _)) (chain both (chain (merge.of_le (fun _ => Stage.cost _)) ex))
end Foundations.SigmaReplayFrozenCost
