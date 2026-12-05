import Definitions.Def_Foundations_Yao_PrepMachine

/-! Uniform cost of constructing the successful query's entire machine input.
The code, its clock and all work-tape costs are included. -/
set_option maxHeartbeats 3000000
namespace Foundations.Yao.PrepCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling MerkleBounds

structure Args where
  p : Params
  k : ℕ
  κ : ℕ
  ι : ℕ
  j : ℕ
  b : Bool
  T : ℕ

def size (a : Args) := a.p.secBits+a.p.inputs+a.p.gates+a.p.outputs+a.k+a.κ+a.ι+a.T
abbrev P := Poly size

private theorem comp {M Q : Args → Machine} (hm : P (fun a => (M a).cost)) (hq : P (fun a => (Q a).cost)) :
    P (fun a => ((M a).andThenLin (Q a)).cost) :=
  (((MerkleBounds.const 500000).mul hm).mul hq).of_le (fun a => Machine.cost_andThenLin_le_mul ..)

theorem cost : P (fun a => (PrepMachine.machine a.p a.k a.κ a.ι a.j a.b a.T).cost) := by
  have i : P (fun a => a.p.inputs) := linear fun a => by unfold size;omega
  have g : P (fun a => a.p.gates) := linear fun a => by unfold size;omega
  have o : P (fun a => a.p.outputs) := linear fun a => by unfold size;omega
  have k : P (fun a => a.k) := linear fun a => by unfold size;omega
  have κ : P (fun a => a.κ) := linear fun a => by unfold size;omega
  have ι : P (fun a => a.ι) := linear fun a => by unfold size;omega
  have t : P (fun a => a.T) := linear fun a => by unfold size;omega
  have w : P (fun a => nW a.p) := by unfold nW;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have cb : P (fun a => circuitBound a.p) := by unfold circuitBound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have l : P (fun a => HandlerSeed.L a.κ a.p.gates) := by unfold HandlerSeed.L;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have n : P (fun a => OneShotSeed.count a.p a.κ) := by unfold OneShotSeed.count OneShotSeed.slots coinCount;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have N : P (fun a => KernelGuard.bound a.p a.κ a.T) := by unfold KernelGuard.bound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have bw : P (fun a => HybridLayout.blockWidth a.p a.κ) := by unfold HybridLayout.blockWidth;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have bits : P (fun a => PrepBank.bits a.p a.κ) := by unfold PrepBank.bits HybridRecords.width;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have space : P (fun a => PrepBank.space a.p a.κ) := by unfold PrepBank.space;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have clearB : P (fun a => PrepMachine.clearBound a.p a.κ) := by unfold PrepMachine.clearBound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have B : P (fun a => PrepMachine.finishBound a.p a.κ) := by unfold PrepMachine.finishBound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  let pw := fun a : Args => PRF.paramsWord (prfParams a.k a.κ a.ι)
  have hW : P (fun a => (pw a).length) := by
    simp only [pw,PRF.paramsWord,prfParams,PRFMAC.length_four,unary,List.length_replicate];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have start : P (fun a => (PrepLoad.start a.b (KernelGuard.bound a.p a.κ a.T)).cost) := by
    apply Poly.of_le _ (fun a : Args => PrepLoad.cost_start a.b (KernelGuard.bound a.p a.κ a.T));repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have cl : P (fun a => (ClearMachine.machine a.p).cost) := by
    apply Poly.of_le _ (fun a : Args => ClearMachine.cost_machine a.p)
    unfold ClearMachine.bound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have carry : P (fun a => (Carry.onFirst (ClearMachine.machine a.p) (16*KernelGuard.bound a.p a.κ a.T+20)).cost) := by
    apply Poly.of_le _ (fun a : Args => Carry.cost_onFirst_le (ClearMachine.machine a.p) (16*KernelGuard.bound a.p a.κ a.T+20))
    unfold Carry.onFirstFactor;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have bank : P (fun a => (PrepBank.machine a.p a.κ a.j (PrepMachine.clearBound a.p a.κ)).cost) := by
    apply Poly.of_le _ (fun a : Args => PrepBank.cost_machine a.p a.κ a.j (PrepMachine.clearBound a.p a.κ));repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have gate : P (fun a => PrepGates.gateBound a.p (pw a) a.κ a.ι) := by
    simp only [PrepGates.gateBound,PrepJobs.work,PrepRowCost.budget,GateRoute.count_gate];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  let nF := fun a : Args => PrepMachine.finishBound a.p a.κ
  change P nF at B
  have finish : P (fun a => (PrepMachine.finish a.p (pw a) a.κ a.ι (nF a)).cost) := by
    have hpc : P (fun a => pcount (PrepMachine.core a.p (pw a) a.κ a.ι (nF a))) := by
      apply Poly.of_le _ (fun a : Args => (PrepMachine.cert a.p (pw a) a.κ a.ι (nF a)).2.2);repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
    apply Poly.of_le _ (fun a : Args => GlueP.cost_parseM_le [36,35,29] (PrepMachine.cert a.p (pw a) a.κ a.ι (nF a)).1
      (nF a+1) (nF a))
    simp only [List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  exact comp (comp start carry) (comp bank finish)

theorem uniform : ∃ C d : ℕ, 1 ≤ d ∧ ∀ (p : Params) (k κ ι : ℕ) (G : Impl PRF.sig)
    (F : List Bool → List Bool → List Bool), PRFComputes (prfParams k κ ι) G F →
    ∀ (A : Machine 1) (j : Fin (nW p)) (b : Bool), ∃ R : Machine 1, ReductionLaw p ι κ F k A R j b ∧
      R.cost ≤ C*(p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1)^d*(PRF.cost G)^d*A.cost^d := by
  obtain ⟨K,r,h⟩ := cost
  apply HybridReduction.uniform_of_prepares (K*2^r) r
  intro p k κ ι G F _ A j b
  let a : Args := ⟨p,k,κ,ι,j,b,A.time⟩
  refine ⟨PrepMachine.machine p k κ ι j b A.time,PrepMachine.prepares p k κ ι j b A.time F,(h a).trans ?_⟩
  let S := p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1
  have hA := Machine.one_le_cost A
  have hG : 1 ≤ PRF.cost G := Machine.one_le_cost (G.machine PRF.Alg.eval)
  have hS : 1 ≤ S := by unfold S;omega
  have hT : A.time ≤ A.cost := by unfold Machine.cost;omega
  have h₁ := Nat.le_mul_of_pos_right S hA
  have h₂ := Nat.le_mul_of_pos_left A.cost hS
  have h₃ : size a+1 ≤ 2*(S*PRF.cost G*A.cost) := by
    have h₄ := Nat.mul_le_mul_right A.cost (Nat.le_mul_of_pos_right S hG)
    change p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+A.time+1 ≤ _
    unfold S at *;omega
  have he := Nat.mul_le_mul_left K (Nat.pow_le_pow_left h₃ r)
  simpa only [S,Nat.mul_pow,Nat.mul_assoc] using he

end Foundations.Yao.PrepCost
