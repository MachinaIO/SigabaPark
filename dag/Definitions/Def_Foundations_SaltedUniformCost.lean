import Definitions.Def_Foundations_SaltedReducerCost

/-! # Parameter-uniform whole-machine cost for both salted forgery reducers -/
namespace Foundations.SaltedUniformCost
open SigabaNeo MerkleBounds SaltedReducerCost SaltedSignatureReducer TDFExchange LinearSigma.Generic

structure Input where
  mode : Bool
  b : ℕ
  k : ℕ
  H : Machine
  lens : List ℕ
  A : Machine 1
  lim : ℕ

def size (x : Input) := x.b+x.k+x.H.cost+(x.lens.map (·+11)).sum+x.A.cost+x.lim
abbrev P := Poly size
noncomputable def post (x : Input) := SaltedForgeryTape.extract x.mode x.b x.H
noncomputable def D (x : Input) := driver x.A (post x)
noncomputable def pre (x : Input) := SaltedForgeryTape.request x.mode (max x.b (D x).time) x.k x.H

theorem certificate : P (fun x => (SaltedReducerGame.reducer x.mode x.b x.k x.H x.lens x.A x.lim).cost) := by
  have bb : P Input.b := linear fun x => by unfold size; omega
  have bk : P Input.k := linear fun x => by unfold size; omega
  have bh : P (fun x => x.H.cost) := linear fun x => by unfold size; omega
  have bl : P (fun x => (x.lens.map (·+11)).sum) := linear fun x => by unfold size; omega
  have ba : P (fun x => x.A.cost) := linear fun x => by unfold size; omega
  have bm : P Input.lim := linear fun x => by unfold size; omega
  have bt : P (fun x => x.A.time) := ba.of_le (fun x => by unfold Machine.cost;omega)
  have pp : P (fun x => (post x).cost) := by
    apply Poly.of_le _ (fun x : Input => SaltedForgeryTape.extractCost x.mode x.b x.H)
    unfold charge cap Carry.onFirstFactor
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have pt : P (fun x => (post x).time) := pp.of_le (fun x => GGMRoutine.time_le_cost' _)
  have dc : P (fun x => (D x).cost) := by
    have cl : P (fun x => (ThresholdOracleClock.machine x.A).cost) := by
      apply Poly.of_le _ (fun x : Input => ThresholdOracleClock.cost x.A)
      repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
    apply Poly.of_le _ (fun x : Input => OutQ.cost_outQuery_le (ThresholdOracleClock.machine x.A) (post x).time)
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have dt : P (fun x => (D x).time) := dc.of_le (fun x => by unfold Machine.cost;omega)
  have bound : P (fun x => max x.b (D x).time) := (bb.add dt).of_le (fun x => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
  have pr : P (fun x => (pre x).cost) := by
    apply Poly.of_le _ (fun x : Input => SaltedForgeryTape.requestCost x.mode (max x.b (D x).time) x.k x.H)
    unfold charge cap Carry.onFirstFactor
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have pd : P (fun x => paddedCharge (pre x).cost (post x).cost) := by unfold paddedCharge;repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have pc : P (fun x => SaltedHandlerCost.count x.lens ((pre x).cost+x.lim+1) x.lim) := by unfold SaltedHandlerCost.count;repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have sc : P (fun x => scale (pre x).cost (post x).cost (D x).time x.lim x.lens) := by
    simp only [scale,SaltedHandlerCost.states,SaltedHandlerCost.clock,tapeCharge]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  unfold D at sc dc
  apply Poly.of_le _ (fun x : Input => aggregate x.A (pre x) (post x) x.lens x.lim)
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem uniform : ∃ c e : ℕ, ∀ (mode : Bool) (b k : ℕ) (H : Machine) (lens : List ℕ) (A : Machine 1) (lim : ℕ),
    (SaltedReducerGame.reducer mode b k H lens A lim).cost ≤ c*(b+k+H.cost+(lens.map (·+11)).sum+A.cost+lim+1)^e := by
  obtain ⟨c,e,h⟩ := certificate
  exact ⟨c,e,fun mode b k H lens A lim => h ⟨mode,b,k,H,lens,A,lim⟩⟩
end Foundations.SaltedUniformCost
