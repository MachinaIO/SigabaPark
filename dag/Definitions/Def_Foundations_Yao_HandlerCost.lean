import Definitions.Def_Foundations_Yao_HandlerForward
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! Uniform overhead of the complete forwarding and inlining pipeline relative
to the residual kernel, including the exponential-in-tapes description factor. -/
set_option maxHeartbeats 4000000
namespace Foundations.Yao.HandlerCost
open SigabaNeo SigabaNeo.Inline Cslib Garbling MerkleBounds MRoutine GGMRoutine Relay InlineFwd

structure Args where
  p : Params
  ι : ℕ
  κ : ℕ
  K : Machine
  A : Machine 1

def size (x : Args) := x.p.secBits+x.p.inputs+x.p.gates+x.p.outputs+x.ι+x.κ+x.K.cost+x.A.cost
abbrev P := Poly size
noncomputable def M (x : Args) := HandlerSeed.localM x.p x.κ x.A.time x.K
noncomputable def H (x : Args) := HandlerForward.handler x.p x.ι x.κ x.A.time (M x)
noncomputable def B (x : Args) := reductionMachine (H x) x.p x.κ x.A

private theorem hiMax {f g : Args → ℕ} (hf : P f) (hg : P g) : P (fun x => max (f x) (g x)) :=
  (hf.add hg).of_le (fun x => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

private theorem szN {f : Args → ℕ} (hf : P f) : P (fun x => Nat.size (f x)) :=
  hf.of_le (fun x => size_le_self'' _)

local macro "cert" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible exact MerkleBounds.const _
    | with_reducible apply szN
    | with_reducible apply hiMax
    | with_reducible apply Poly.pow
    | with_reducible apply Poly.add
    | with_reducible apply Poly.mul)

theorem overhead : ∃ C e : ℕ, ∀ x, (B x).cost ≤ C*(size x+1)^e := by
  change P (fun x => (B x).cost)
  have s : P (fun x => x.p.secBits) := linear fun x => by unfold size; omega
  have i : P (fun x => x.p.inputs) := linear fun x => by unfold size; omega
  have g : P (fun x => x.p.gates) := linear fun x => by unfold size; omega
  have o : P (fun x => x.p.outputs) := linear fun x => by unfold size; omega
  have w : P (fun x => nW x.p) := by unfold nW; cert
  have idw : P (fun x => x.ι) := linear fun x => by unfold size; omega
  have k : P (fun x => x.κ) := linear fun x => by unfold size; omega
  have kc : P (fun x => x.K.cost) := linear fun x => by unfold size; omega
  have ac : P (fun x => x.A.cost) := linear fun x => by unfold size; omega
  have clockA : P (fun x => x.A.time) := ac.of_le (fun x => by unfold Machine.cost; omega)
  have E : P (fun x => HandlerSeed.L x.κ x.p.gates) := by unfold HandlerSeed.L; cert
  have nb : P (fun x => HandlerSeed.N x.κ x.p.gates x.A.time) := by unfold HandlerSeed.N; cert
  have coins : P (fun x => OneShotSeed.count x.p x.κ) := by
    unfold OneShotSeed.count OneShotSeed.slots coinCount; cert
  have sampler : P (fun x => (HandlerSeed.sample x.p x.κ x.A.time).cost) := by
    apply Poly.of_le _ (fun x : Args => HandlerSeed.cost_sample x.p x.κ x.A.time)
    cert
  have mc : P (fun x => (M x).cost) := by
    apply Poly.of_le _ (fun x : Args => Machine.cost_andThenLin_le_mul (HandlerSeed.sample x.p x.κ x.A.time) x.K)
    cert
  have xx : P (fun x => XX x.A.time (HandlerSeed.L x.κ x.p.gates) (M x)) := by unfold XX; cert
  have st : P (fun x => Fintype.card (H x).State) := by
    have hh : ∀ x, Fintype.card (H x).State =
        Fintype.card (HostBatch.batch (x.κ+1) (x.A.time+1) (HostBatch.points x.ι x.p.gates)).State +
          (routM x.A.time (HandlerSeed.L x.κ x.p.gates) (M x) 0).states := by
      intro x
      let U := HostBatch.batch (x.κ+1) (x.A.time+1) (HostBatch.points x.ι x.p.gates)
      let V := routM x.A.time (HandlerSeed.L x.κ x.p.gates) (M x) 0
      rw [← Nat.card_eq_fintype_card]
      change Nat.card (U.State ⊕ V.State) = Fintype.card U.State + Fintype.card V.State
      rw [Nat.card_sum,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    apply Poly.of_le _ (fun x : Args => (hh x).le.trans (Nat.add_le_add
      (HostBatch.batch_states _ (x.ι+3) _ _ (HostBatch.point_width x.ι x.p.gates))
      (states_routM_le ..)))
    simp only [HostBatch.points_length,HostBatch.stateStep]; cert
  have ht : P (fun x => (H x).time) := by
    apply Poly.of_le _ (fun x : Args => Nat.add_le_add
      (HostBatch.batch_time _ (x.ι+3) (x.κ+1) (x.A.time+1) _ (HostBatch.point_width x.ι x.p.gates) le_rfl)
      (tT_le x.A.time (HandlerSeed.L x.κ x.p.gates) (M x)))
    simp only [HostBatch.points_length,HostBatch.timeStep,queryTime]; cert
  have tape : P (fun x => (M x).tapes) := mc.of_le (fun x => tapes_le' _)
  have powT : P (fun x => 3^(2*1+2+(42+mTapes (M x)))) := by
    have hp := mc.of_le (fun x => pow_tapes_le' (M x))
    have eqn (x : Args) : 3^(2*1+2+(42+mTapes (M x))) = 3^49*(3^(M x).tapes)^2 := by
      rw [show 2*1+2+(42+mTapes (M x)) = 49 + 2*(M x).tapes by unfold mTapes;omega,pow_add,pow_mul']
    simp only [eqn]; cert
  have nt : P (fun x => 2*1+2+(42+mTapes (M x))) := by unfold mTapes; cert
  have Z : P (fun x => 1+∑ o : Fin 1, (9+((H₀ (fun _ : Fin 1 => H x)) o).states)) := by
    simp only [Fin.sum_univ_one]
    change P (fun x => 1+(9+Fintype.card (Option (H x).State)))
    simp only [Fintype.card_option]; cert
  have ld : P (fun x => linDescFactor (H₀ (fun _ : Fin 1 => H x))) := by unfold linDescFactor; cert
  have reply : P (fun x => stepReplyBound x.p x.κ) := by unfold stepReplyBound; cert
  have lf : P (fun x => fwdFactor0 (fun _ : Fin 1 => H x) (H x).time (stepReplyBound x.p x.κ) 1) := by
    unfold fwdFactor0 linFactor; cert
  have pw : P (fun x => (paramsWord x.p).length) := by
    simp only [paramsWord,PRFMAC.length_four,unary,List.length_replicate]; cert
  apply Poly.of_le _ (fun x : Args => cost_reductionMachine (H x) x.p x.κ x.A)
  unfold fixFactor; cert

/-- Uniform inlining theorem for a compiled local kernel, retaining both its
description-length cost and its exact one-shot semantics. -/
theorem reduction_of_kernel : ∃ C e : ℕ, 1 ≤ e ∧
    ∀ (p : Params) (k ι κ : ℕ) (F : List Bool → List Bool → List Bool)
      (A : Machine 1) (j : Fin (nW p)) (b : Bool) (K : Machine),
      HandlerSeed.KernelRuns K p ι κ F j b A.time →
      ∃ R : Machine 1, ReductionLaw p ι κ F k A R j b ∧
        R.cost ≤ C*(p.secBits+p.inputs+p.gates+p.outputs+ι+κ+K.cost+A.cost+1)^e := by
  obtain ⟨C,e,h⟩ := overhead
  refine ⟨C,e+1,by omega,?_⟩
  intro p k ι κ F A j b K hk
  let x : Args := ⟨p,ι,κ,K,A⟩
  refine ⟨B x,HandlerForward.reduction A j b hk,(h x).trans ?_⟩
  change C*(size x+1)^e ≤ C*(size x+1)^(e+1)
  gcongr <;> omega

end Foundations.Yao.HandlerCost
