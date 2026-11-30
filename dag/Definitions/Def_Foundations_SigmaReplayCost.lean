import Definitions.Def_Foundations_SigmaReplayLoop
import Definitions.Def_Foundations_GQExtractCost

/-! # Uniform cost of bounded repeat-until-success scheduling -/
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Foundations.SigmaReplayCost
open SigabaNeo SigabaNeo.Tape SigmaReplayLoop SigmaReplayQueue
open GQCost MerkleBounds ShamirRoot RSAHashStages RSAHashWires
structure Params where
  B : ℕ
  j : ℕ
  a : ℕ
  K : ℕ
  R : Machine
def size (p : Params) := p.B+p.j+p.a+p.K+p.R.cost
abbrev P := Poly size
theorem coordinates : P Params.B ∧ P Params.j ∧ P Params.a ∧ P Params.K ∧ P (fun p => p.R.cost) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply linear <;> intro p <;> unfold size <;> omega

theorem nP : P (fun p => length p.B p.j p.a) := by
  obtain ⟨hb,hj,ha,_,_⟩ := coordinates
  simp only [length,bytes,widths,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem tickP : P (fun p => (tick p.B p.j p.a p.R).bound) := by
  obtain ⟨hb,hj,ha,_,hm⟩ := coordinates
  have a : P (fun p => p.B*p.a-p.a) := (hb.mul ha).of_le (fun _ => Nat.sub_le ..)
  unfold tick live
  apply GQExtractCost.branchP nP (sqStage (sv _ _ _ nP ?_ hm)
    (GQExtractCost.branchP ?_ (rt _ _ ?_ ?_) (rt _ _ ?_ ?_))) (rt _ _ nP ?_)
  all_goals simp only [saveArg,shift,stay,tuple,bytes,width,widths,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.length_replicate]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply min_poly_left | apply drop_poly
where
  min_poly_left {f g : Params → ℕ} (h : P f) : P (fun i => min (f i) (g i)) := h.of_le (fun _ => min_le_left ..)
  drop_poly {f g : Params → ℕ} (h : P f) : P (fun i => f i-g i) := h.of_le (fun _ => Nat.sub_le ..)

theorem uniform : ∃ C d : ℕ, ∀ p : Params, (machine p.B p.j p.a p.K p.R).cost ≤ C*(size p+1)^d := by
  obtain ⟨_,_,_,hk,_⟩ := coordinates
  let n := fun p : Params => length p.B p.j p.a
  have hn : P n := nP
  have cap : P (fun p => capacity (n p)) := ((MerkleBounds.const 2).mul hn).add (MerkleBounds.const 1)
  have s : P (fun p => (route [n p] .input).bound) := by
    apply rt
    all_goals simp only [bytes,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have o : P (fun p => (route [n p] (.reg 0)).bound) := by
    apply rt
    all_goals simp only [bytes,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have sc : P (fun p => (saveState (n p)).cost) := s.of_le (fun p => Stage.cost _)
  have oc : P (fun p => (output (n p)).cost) := o.of_le (fun p => Stage.cost _)
  have t : P (fun p => (tick p.B p.j p.a p.R).M.cost) := tickP.of_le (fun _ => Stage.cost _)
  have bound := ((MerkleBounds.const GGMHM.KL).mul (((((cap.add hk).add sc).add oc).add (MerkleBounds.const 1)).pow 8)).mul (t.pow 6)
  apply bound.of_le
  intro p
  exact (MLoop.cost_loopMachine_le_pow ..).trans (Nat.mul_le_mul_right _ (GGMHM.loopC_le ..))
end Foundations.SigmaReplayCost
