import Definitions.Def_Foundations_SigmaAdaptiveQueue

namespace Foundations.SigmaAdaptiveQueueCost
open SigabaNeo Cslib SigmaAdaptiveQueue MerkleBounds GQCost GQTape ShamirRoot RSAHashStages RSAHashWires
def size (i : Config) := i.g+i.n+i.record+i.B+i.a+i.K+i.solver.cost
theorem uniform : ∃ C d : ℕ,∀ i : Config,(driver i).cost≤C*(size i+1)^d := by
  have g : Poly size Config.g := linear (by intro i;unfold size;omega)
  have n : Poly size Config.n := linear (by intro i;unfold size;omega)
  have b : Poly size Config.B := linear (by intro i;unfold size;omega)
  have a : Poly size Config.a := linear (by intro i;unfold size;omega)
  have k : Poly size Config.K := linear (by intro i;unfold size;omega)
  have r : Poly size Config.record := linear (by intro i;unfold size;omega)
  have f : Poly size (fun i => i.solver.cost) := linear (by intro i;unfold size;omega)
  have j : Poly size slot := by unfold slot SigmaAdaptiveSplice.width;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
  obtain ⟨U,e,hu⟩ := SigmaAdaptiveSpliceCost.uniform
  have samp := (((MerkleBounds.const U).mul (((g.add n).add (MerkleBounds.const 1)).pow e))).of_le (fun i => hu i.g i.n)
  have carry : Poly size (fun i => (sample i).cost) := by
    apply Poly.of_le _ (fun i : Config => Carry.cost_onFirst_le (SigmaAdaptiveSplice.machine i.g i.n) (slot i))
    unfold Carry.onFirstFactor
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
  obtain ⟨V,u,hv⟩ := SigmaReplayFixedWidth.uniform
  have endP := (((MerkleBounds.const V).mul ((((a.add (MerkleBounds.const 1)).add f).add (MerkleBounds.const 1)).pow u))).of_le (fun i => hv (i.a+1) i.solver)
  have chain {l r : Config → Machine} (hl : Poly size (fun i => (l i).cost)) (hr : Poly size (fun i => (r i).cost)) :
      Poly size (fun i => ((l i).andThenLin (r i)).cost) :=
    (((MerkleBounds.const 500000).mul hl).mul hr).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
  have tr : Poly size (fun i => (trial i).cost) := chain carry endP
  obtain ⟨M,m,hm⟩ := SigmaReplayCost.uniform
  have loop := (((MerkleBounds.const M).mul ((((((b.add j).add a).add k).add tr).add (MerkleBounds.const 1)).pow m))).of_le
    (fun i => hm ⟨i.B,slot i,i.a,i.K,trial i⟩)
  obtain ⟨K,t,ht⟩ := SigmaSessionInitCost.uniform
  have init := (((MerkleBounds.const K).mul ((((b.add j).add a).add (MerkleBounds.const 1)).pow t))).of_le (fun i => ht i.B (slot i) i.a)
  have sl : Poly size (fun i => stateLen i) := by
    simp only [stateLen,SigmaReplayLoop.length,SigmaReplayQueue.widths,RSAHashStages.bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have prep : Poly size (fun i => (routeN (stateLen i) [] (.framed .input)).bound) := by
    apply wire sl
    simp only [RSAHashWires.width]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact chain init (chain (prep.of_le (fun i => Stage.cost _)) loop)
end Foundations.SigmaAdaptiveQueueCost
