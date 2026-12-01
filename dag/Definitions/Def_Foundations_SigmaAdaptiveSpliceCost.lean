import Definitions.Def_Foundations_SigmaAdaptiveSplice

namespace Foundations.SigmaAdaptiveSpliceCost
open SigabaNeo SigabaNeo.Tape.Prog Cslib GlueP GGMHM ElGamalM GQTape ShamirRoot RSAHashWires RSAHashStages GQCost MerkleBounds
def size (i : ℕ × ℕ) := i.1+i.2
theorem uniform : ∃ K d : ℕ,∀ g n,(SigmaAdaptiveSplice.machine g n).cost≤K*(g+n+1)^d := by
  have g : Poly size Prod.fst := linear (by intro i;unfold size;omega)
  have n : Poly size Prod.snd := linear (by intro i;unfold size;omega)
  have h := g.add n
  have j : Poly size (fun i => SigmaAdaptiveSplice.width i.1 i.2) := ((MerkleBounds.const 2).mul h).add (MerkleBounds.const 3)
  have coinsP : Poly size (fun i => (SigmaORView.coins (i.1+i.2)).bound) :=
    (MerkleBounds.const KM).mul ((((MerkleBounds.const 3).mul h).add (MerkleBounds.const 2)).pow 2)
  have coinCost : Poly size (fun i => (SigmaORView.coins (i.1+i.2)).M.cost) := coinsP.of_le (fun i => Stage.cost _)
  have carry : Poly size (fun i => (Carry.onFirst (SigmaORView.coins (i.1+i.2)).M (2*(SigmaAdaptiveSplice.width i.1 i.2)+2)).cost) := by
    apply Poly.of_le _ (fun i => Carry.cost_onFirst_le ..)
    unfold Carry.onFirstFactor
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have w : Poly size (fun i => width (SigmaAdaptiveSplice.width i.1 i.2) [] (tuple [.literal [],.input])) := by
    simp only [width,tuple,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have drawP : Poly size (fun i => (SigmaReplayClosedSplice.draw (i.1+i.2) (SigmaAdaptiveSplice.width i.1 i.2)).bound) := sqStage (wire j w) carry
  have rtP : Poly size (fun i => (route [(i.1+i.2),(SigmaAdaptiveSplice.width i.1 i.2)] (.cat (.framed (.reg 0)) (.reg 1))).bound) := by
    apply rt
    all_goals simp only [width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have sp : Poly size (fun i => (SigmaAdaptiveSplice.splice i.1 i.2).cost) := by
    apply Poly.of_le _ (fun i : ℕ × ℕ => cost_parseM_le [1,2,3,4] (SigmaAdaptiveSplice.shape i.1 i.2).1 _ _)
    simp only [SigmaAdaptiveSplice.code,pcount,pcount_mvL,pcount_dropL,pcount_frmL,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have chain {a b : ℕ × ℕ → Machine} (ha : Poly size (fun i => (a i).cost)) (hb : Poly size (fun i => (b i).cost)) :
      Poly size (fun i => ((a i).andThenLin (b i)).cost) :=
    (((MerkleBounds.const 500000).mul ha).mul hb).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  have all : Poly size (fun i => (SigmaAdaptiveSplice.machine i.1 i.2).cost) :=
    chain (drawP.of_le (fun _ => Stage.cost _)) (chain (rtP.of_le (fun _ => Stage.cost _)) sp)
  obtain ⟨K,d,H⟩ := all
  exact ⟨K,d,fun g n => H (g,n)⟩
end Foundations.SigmaAdaptiveSpliceCost
