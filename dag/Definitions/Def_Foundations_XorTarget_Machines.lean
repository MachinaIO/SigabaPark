import Definitions.Def_Foundations_XorTarget_Routes

/-! # The XOR hash evaluator and second-preimage finder of Theorem 8.12 -/
namespace Foundations.XorTarget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open TDFExchange OTP
open LinearSigma.Generic (stage stage_run cost_stage charge)

noncomputable def mask (b : ℕ) :=
  (otpMachine 0 b).andThenLin (router (unbox (2*b+1)))

theorem mask_run (b : ℕ) (x k : Word) (hx : x.length ≤ b) (hk : k.length ≤ b) :
    (mask b).run (encodeTuple [[],x,k]) = PMF.pure (xorWord x k) := by
  rw [mask,Machine.run_andThenLin,otpMachine_run,PMF.pure_bind,run_unbox,
    PRFMAC.dec1_encodeTuple_single]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil]; omega
  · simp [inLen,Prog.encodeTuple_cons,Prog.encodeTuple_nil]; omega

def maskCost (b : ℕ) :=
  500000 * (2*(1956*(16*b+13)^2+710*(16*b+13)+80+80117100)) *
    (routeK*(2*b+1+1)^4)

theorem mask_cost (b : ℕ) : (mask b).cost ≤ maskCost b := by
  have hc := cost_impl 0 b
  rw [N_eq] at hc
  have h₂ : Cipher.cost (impl 0 b) = 2*(otpMachine 0 b).cost := by
    simp only [Cipher.cost,impl,Machine.cost]; ring
  rw [h₂] at hc
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  have h₁ : (otpMachine 0 b).cost ≤ 2*(1956*(16*b+13)^2+710*(16*b+13)+80+80117100) := by
    simpa only [Nat.mul_zero,Nat.zero_add] using (show (otpMachine 0 b).cost ≤ N 0 b from by rw [← cost_impl,h₂]; omega) |>.trans (N_eq 0 b).le
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) (cost_router _ (unbox_weight _))

noncomputable def evaluator (b : ℕ) (H : Machine) :=
  (router (xorArgs b).block).andThenLin ((mask b).andThenLin H)

theorem eval_run (b : ℕ) (H : Machine) (x k : Word) (hx : x.length ≤ b) (hk : k.length ≤ b) :
    (evaluator b H).run (encodeTuple [x,k]) = H.run (xorWord x k) := by
  rw [evaluator,Machine.run_andThenLin,xorArgs_run _ _ _ hx hk,PMF.pure_bind,
    Machine.run_andThenLin,mask_run _ _ _ hx hk,PMF.pure_bind]

def evalCost (b h : ℕ) := 500000*(routeK*(b+1)^4)*(500000*maskCost b*h)

theorem eval_cost (b : ℕ) (H : Machine) : (evaluator b H).cost ≤ evalCost b H.cost := by
  exact (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (cost_router _ (xorArgs_weight b)))
    ((Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mask_cost b)))))

noncomputable def finder (b : ℕ) (m : Word) (A : Machine) :=
  (router (targetArgs b m).block).andThenLin ((mask b).andThenLin
    (stage b (duplicate b) A ((router (xorArgs b).block).andThenLin (mask b))))

theorem finder_run (b : ℕ) (m x : Word) (A : Machine) (hm : m.length ≤ b)
    (hx : x.length ≤ b) (ha : A.time ≤ b) :
    (finder b m A).run x = (A.run (xorWord x m)).map (fun y => xorWord y (xorWord x m)) := by
  rw [finder,Machine.run_andThenLin,targetArgs_run _ _ _ hx hm,PMF.pure_bind,
    Machine.run_andThenLin,mask_run _ _ _ hx hm,PMF.pure_bind]
  rw [PMF.map]
  apply stage_run _ _ _ _ _ _ [xorWord x m] _ _ (duplicate_run _ _ (by simpa)) rfl
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · intro y hy
    have hv := (ElGamalM.length_le_time_of_mem _ _ _ hy).trans ha
    rw [Machine.run_andThenLin,xorArgs_run _ _ _ hv (by simpa),PMF.pure_bind,mask_run _ _ _ hv (by simpa)]

    rfl

def finderCost (b a : ℕ) :=
  let r := routeK*(b+1)^4
  500000*r*(500000*maskCost b*(charge b a*(500000*r*maskCost b)))

theorem finder_cost (b : ℕ) (m : Word) (A : Machine) :
    (finder b m A).cost ≤ finderCost b A.cost := by
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (targetArgs_weight b m)))
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (mask_cost b))
  apply (cost_stage _ _ _ _ _ (duplicate_weight b) le_rfl).trans
  apply Nat.mul_le_mul_left
  exact (Machine.cost_andThenLin_le_mul _ _).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (xorArgs_weight b))) (mask_cost b))

end Foundations.XorTarget
