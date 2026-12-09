import Definitions.Def_Foundations_CommittedTerminal

/-! # Joint price of the adaptive DDH terminal stages -/
namespace Foundations.CommittedTerminal
open SigabaNeo MerkleBounds SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP Turing.MultiTapeTM
open GenericThresholdSig.KeyLoop LinearSigma.Generic

private theorem prefix_cost (cap : ℕ) : (prepend (frame []) cap).cost ≤
    (KM+6*3^42*65*241)*(3*cap+7)^2 := by
  apply (cost_boundedM_le _ (lf _ _) cap).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [putPrefix,pcount,pcount_putW,pcount_mvL]; omega

theorem local_poly {ι : Type} {z cap : ι → ℕ} {M : ι → Machine}
    (c : Poly z cap) (m : Poly z (fun a => (M a).cost)) : Poly z (fun a => (localCall (cap a) (M a)).cost) := by
  have h := ((const (KM+6*3^42*65*241)).mul ((((const 3).mul c).add (const 7)).pow 2)).of_le
    (fun a => prefix_cost (cap a))
  have s := ((((const 4).mul (c.add (const 1))).add (const 15921400)).mul m).of_le
    (fun a => Carry.cost_onFirst_le (M a) (cap a+1))
  exact (((const 500000).mul h).mul s).of_le (fun a => Machine.cost_andThenLin_le_mul ..)

theorem poly {ι : Type} {z cap t n m : ι → ℕ} {first arith test : ι → Machine}
    (hc : Poly z cap) (ht : Poly z t) (hn : Poly z n) (hm : Poly z m)
    (h₁ : Poly z (fun a => (first a).cost)) (h₂ : Poly z (fun a => (arith a).cost))
    (h₃ : Poly z (fun a => (test a).cost)) :
    Poly z (fun a => (machine (cap a) (t a) (n a) (m a) (first a) (arith a) (test a)).cost) := by
  have h := ((const TDFExchange.routeK).mul (((ht.mul ((hn.add (const 1)).add hm)).add (const 1)).pow 4)).of_le
    (fun a => bits_cost (t a*count (n a) (m a)))
  have last := (((const 500000).mul h₂).mul h₃).of_le (fun a => Machine.cost_andThenLin_le_mul (arith a) (test a))
  have mid := (((const 500000).mul (local_poly hc h)).mul last).of_le (fun a =>
    Machine.cost_andThenLin_le_mul (localCall (cap a) (bits (t a*count (n a) (m a)))) ((arith a).andThenLin (test a)))
  exact (((const 500000).mul (local_poly hc h₁)).mul mid).of_le (fun a => Machine.cost_andThenLin_le_mul ..)

end Foundations.CommittedTerminal
