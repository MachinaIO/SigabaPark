import Definitions.Def_Foundations_GQDirectTape
/-! # Uniform cost of RSA inversion for a three-channel impersonator
The simulator clock truncates the parameter header to the impersonator's
input horizon. The arithmetic stage counts the exponent in binary. -/
set_option maxHeartbeats 800000
namespace Foundations.GQDirectCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo GQDirectTape SigmaShares ShamirRoot
open RSAHashStages RSAHashWires GQCost MerkleBounds
structure Inputs where
  p : ID.Params
  w : ℕ
  h : ℕ
  n : ℕ
  e : ℕ
  A : Machine 3
def size (i : Inputs) := i.w+i.h+i.e.size+i.A.cost
abbrev P := Poly size
theorem seqM {a b : Inputs → Stage} (ha : P (fun i => (a i).M.cost)) (hb : P (fun i => (b i).M.cost)) :
    P (fun i => (seq (a i) (b i)).M.cost) :=
  (((MerkleBounds.const 500000).mul ha).mul hb).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
theorem routeM (ks : Inputs → List ℕ) (e : Inputs → Expr) (n : P (fun i => bytes (ks i)))
    (w : P (fun i => width (bytes (ks i)) (ks i) (e i))) : P (fun i => (route (ks i) (e i)).M.cost) :=
  (rt _ _ n w).of_le (fun _ => Stage.cost _)
theorem replayP : P (fun i => (replay i.p i.w i.h i.A).cost) := by
  open SchnorrID SchnorrID.SimN IDClosedRewind in
    have raw (i : Inputs) : (Machine.ofPTM (source i.p i.h i.A) (clock i.p i.h i.w i.A)).cost ≤
        costK*i.A.cost*(i.w+i.h+1)^costE := by
      rw [source,cost_ofPTM_ren]
      exact cost_simN_le _ _ _ _ _ (by unfold digits;omega)
    have w : P Inputs.w := linear (fun i => by unfold size;omega)
    have h : P Inputs.h := linear (fun i => by unfold size;omega)
    have a : P (fun i => i.A.cost) := linear (fun i => by unfold size;omega)
    exact ((MerkleBounds.const 101000000).mul (((MerkleBounds.const costK).mul a).mul
      (((w.add h).add (MerkleBounds.const 1)).pow costE))).of_le fun i =>
        (Pipe.cost_pipeM_le ..).trans (Nat.mul_le_mul_left _ (raw i))

attribute [local irreducible] replay GQExtract.extractor
theorem uniform : ∃ K d : ℕ,∀ i : Inputs,(inverter i.p i.w i.h i.n i.e i.A).cost≤K*(size i+1)^d := by
  have w : P Inputs.w := linear (fun i => by unfold size;omega)
  have h : P Inputs.h := linear (fun i => by unfold size;omega)
  have e : P (fun i => i.e.size) := linear (fun i => by unfold size;omega)
  obtain ⟨K,d,b⟩ := GQExtractCost.uniform
  have ex : P (fun i => (GQExtract.extractor i.w i.h i.e).M.cost) :=
    ((MerkleBounds.const K).mul (((((w.add h).add e).add (MerkleBounds.const 1)).pow d))).of_le (fun i => b ..)
  have l : P (fun i => limbs2 i.h i.w) := (((MerkleBounds.const 2).mul h).add ((MerkleBounds.const 2).mul w)).add (MerkleBounds.const 2)
  have both : P (fun i => limbs2 (limbs2 i.h i.w) (limbs2 i.h i.w)) := (((MerkleBounds.const 2).mul l).add ((MerkleBounds.const 2).mul l)).add (MerkleBounds.const 2)
  have initial : P (fun i => (routeN i.w [] (tuple [.input])).M.cost) := by
    have ww : P (fun i => width i.w [] (tuple [.input])) := by
      simp only [width,tuple];with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    exact (wire w ww).of_le (fun _ => Stage.cost _)
  have saveP : P (fun i => (save [i.w] (.reg 0) (SigmaParallel.stage (replay i.p i.w i.h i.A))).M.cost) := by
    apply Poly.of_le (g:=fun i : Inputs => (save [i.w] (.reg 0) (SigmaParallel.stage (replay i.p i.w i.h i.A))).bound) _ (fun _ => Stage.cost _)
    apply sv _ _ _ ?_ ?_ replayP
    all_goals simp only [width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  change P (fun i => (wrap i.w i.h i.n i.e (replay i.p i.w i.h i.A)).M.cost)
  unfold wrap finish
  apply seqM initial (seqM saveP (seqM (routeM _ _ ?_ ?_) (seqM (routeM _ _ ?_ ?_) ex)))
  all_goals simp only [width,bytes,tuple,flatten,GQDirectTape.args,firstField,secondField,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
end Foundations.GQDirectCost
