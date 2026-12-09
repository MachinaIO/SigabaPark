import Definitions.Def_Foundations_TDFExchange_Machines

/-! # Uniform cost of both parties and the eavesdropper reduction -/
namespace Foundations.TDFExchange
open SigabaNeo SigabaNeo.Tape Cslib
variable (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig)
local notation "b" => budget p q I
local notation "X" => (budget p q I + 1)
local notation "tp" => TDF.paramsWord p
local notation "kp" => KeyExchange.paramsWord q

def carryK := 16000000*500000*routeK
def bobK := 500000^3*routeK^2*carryK^2
def honestK := 2*(500000*routeK)+bobK
def redK := 500000*routeK

theorem carry_cost (i : TDF.Alg) : (Carry.onFirst (norm p q I i) (cap b)).cost ≤ carryK*X^6 := by
  have h := (bounds p q I).2.2 i
  have hi : (I.machine i).cost ≤ X := by omega
  calc
    _ ≤ Carry.onFirstFactor (cap b)*(norm p q I i).cost := Carry.cost_onFirst_le _ _
    _ ≤ (16000000*X)*(500000*X*(routeK*X^4)) := by
      apply Nat.mul_le_mul
      · unfold Carry.onFirstFactor cap; omega
      · exact (Machine.cost_andThenLin_le_mul _ _).trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) (cost_router _ (unbox_weight _)))
    _ = _ := by unfold carryK; ring

theorem bob_cost : (bob p q I).cost ≤ bobK*X^20 := by
  unfold bob
  calc
    _ ≤ 500000*(routeK*X^4)*(500000*(carryK*X^6)*(500000*(routeK*X^4)*(carryK*X^6))) := by
      apply (Machine.cost_andThenLin_le_mul _ _).trans
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (sample_weight ..)))
      apply (Machine.cost_andThenLin_le_mul _ _).trans
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (carry_cost ..))
      apply (Machine.cost_andThenLin_le_mul _ _).trans
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (evaluate_weight ..))) (carry_cost ..)
    _ = _ := by unfold bobK; ring

theorem honest_cost : KeyExchange.cost (impl p q I) ≤ honestK*X^20 := by
  have party (r : CSM.Route (cap b)) (hr : r.weight ≤ 100) (i : TDF.Alg) :
      ((router r).andThenLin (I.machine i)).cost ≤ (500000*routeK)*X^20 := by
    have hi := (bounds p q I).2.2 i
    calc
      _ ≤ 500000*(routeK*X^4)*X := (Machine.cost_andThenLin_le_mul _ _).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router r hr)) (by omega))
      _ = (500000*routeK)*X^5 := by ring
      _ ≤ _ := by gcongr <;> first | omega | decide
  have h1 := party _ (first_weight b tp) TDF.Alg.keyGen
  have h2 := bob_cost p q I
  have h3 := party _ (two_weight b tp) TDF.Alg.invert
  change ((impl p q I).machine 0).cost ≤ _ at h1
  change ((impl p q I).machine 1).cost ≤ _ at h2
  change ((impl p q I).machine 2).cost ≤ _ at h3
  unfold KeyExchange.cost honestK
  rw [Nat.add_mul,two_mul,Nat.add_mul]
  simp only [KeyExchange.Alg.alice1,KeyExchange.Alg.bob,KeyExchange.Alg.alice2,Machine.cost] at *
  omega

theorem attacker_cost (A : Machine) : (attacker p q I A).cost ≤ redK*X^4*A.cost := by
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  rw [redK,Nat.mul_assoc 500000 routeK]
  gcongr
  exact cost_router _ (two_weight ..)

end Foundations.TDFExchange
