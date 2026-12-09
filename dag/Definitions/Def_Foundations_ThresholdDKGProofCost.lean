import Definitions.Def_Foundations_ThresholdDKGProofPipeline

namespace Foundations.ThresholdDKGProofCost
open SigabaNeo MerkleBounds ThresholdDKGProofPipeline GenericThresholdSig.KeyGenTape
open GenericThresholdDec.UniformCost
structure Inputs where
  F : Impl NIProof.sig
  p : PKE.Params
  E : Impl PKE.sig
  n : ℕ
  B : ℕ
  J : ℕ
  plan : Machine
  finish : Machine

def size (i : Inputs) := i.n+i.B+i.J+(encodeTuple [PKE.paramsWord i.p]).length+
    PKE.cost i.E+NIProof.cost i.F+i.plan.cost+i.finish.cost

theorem uniform : ∃ K d : ℕ,∀ i : Inputs,
    (machine i.F i.p i.E i.n i.B i.J i.plan i.finish).cost ≤ K*(size i+1)^d := by
  change Poly size _
  have nb : Poly size Inputs.n := linear (by intro i;unfold size;omega)
  have bb : Poly size Inputs.B := linear (by intro i;unfold size;omega)
  have jb : Poly size Inputs.J := linear (by intro i;unfold size;omega)
  have pl : Poly size (fun i => i.plan.cost) := linear (by intro i;unfold size;omega)
  have fi : Poly size (fun i => i.finish.cost) := linear (by intro i;unfold size;omega)
  have pr : Poly size (fun i => (P i.F).cost) := decoded (linear (by intro i;unfold size NIProof.cost Machine.cost;omega))
  have ve : Poly size (fun i => (V i.F).cost) := decoded (linear (by intro i;unfold size NIProof.cost Machine.cost;omega))
  have pt := pr.of_le (fun i => MLoop.time_le_cost (P i.F))
  let span := ((bb.add ((const 2).mul pt)).add (const 1))
  have rot := ((const (GGMHM.KM+6*3^42*65*241)).mul ((span.add ((const 20).mul (pt.add (const 1)))).pow 2)).of_le
    (fun i => GenericThresholdSig.MapTape.move_cost (P i.F).time (i.B+2*(P i.F).time+1))
  have dup := ((const (GGMHM.KM+6*3^42*65*241)).mul (((const 20).mul (span.add (const 1))).pow 2)).of_le
    (fun i => ThresholdDKGProofReceipt.copy_cost (i.B+2*(P i.F).time+1))
  have pub := seqCost dup (carry ve (((const 4).mul span).add (const 2)))
  have one : Poly size (fun i => (localM i.F i.B).cost) := seqCost (seqCost (carry pr bb) rot) pub
  have all := GenericThresholdSig.BlameTape.map_cost one fi bb jb
  obtain ⟨K,d,h⟩ := machine_cost_uniform
  have gen : Poly size (fun i => (provision i.p i.E i.n).cost) := by
    refine ⟨K,d,fun i => (h false _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
    unfold size PKE.cost Machine.cost
    omega
  exact seqCost gen (seqCost pl all)

end Foundations.ThresholdDKGProofCost
