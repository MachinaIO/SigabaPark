import Definitions.Def_Foundations_ConversationForkTape
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # One resource certificate for both passes of the repeated-session fork -/
namespace Foundations.ConversationForkTape
open SigabaNeo MerkleBounds
structure Charges where
  r : ℕ
  t : ℕ
  cap : ℕ
  prepare : Machine
  adv : Machine
  splice : Machine
  finish : Machine
def Charges.size (a : Charges) := a.r+a.t+a.cap+a.prepare.cost+a.adv.cost+a.splice.cost+a.finish.cost
private noncomputable def core (a : Charges) := a.prepare.andThenLin ((Carry.onFirst a.adv a.cap).andThenLin
  (a.splice.andThenLin ((Carry.onFirst a.adv a.cap).andThenLin a.finish)))
private theorem price : Poly Charges.size (fun a => (SigmaVectorContinuation.machine
    (a.r+a.r) a.t a.cap (core a)).cost) := by
  let P := Poly Charges.size
  have cap : P Charges.cap := linear (fun a => by unfold Charges.size;omega)
  have r : P Charges.r := linear (fun a => by unfold Charges.size;omega)
  have t : P Charges.t := linear (fun a => by unfold Charges.size;omega)
  have prep : P (fun a => a.prepare.cost) := linear (fun a => by unfold Charges.size;omega)
  have adv : P (fun a => a.adv.cost) := linear (fun a => by unfold Charges.size;omega)
  have sp : P (fun a => a.splice.cost) := linear (fun a => by unfold Charges.size;omega)
  have fin : P (fun a => a.finish.cost) := linear (fun a => by unfold Charges.size;omega)
  have ch := ((((const 4).mul cap).add (const 15921400)).mul adv).of_le
    (fun a => Carry.cost_onFirst_le a.adv a.cap)
  have seq (M N : Charges → Machine) (hm : P (fun a => (M a).cost)) (hn : P (fun a => (N a).cost)) :
      P (fun a => ((M a).andThenLin (N a)).cost) :=
    (((const 500000).mul hm).mul hn).of_le (fun a => Machine.cost_andThenLin_le_mul ..)
  have tail := seq _ _ ch fin
  have next := seq _ _ sp tail
  have front := seq _ _ ch next
  have h := seq _ _ prep front
  obtain ⟨K,hK⟩ := SigmaVectorContinuation.uniform_cost
  exact ((((const K).mul (cap.add (const 1))).mul (((t.mul (r.add r)).add (const 1)).pow 4)).mul h).of_le
    (fun a => hK _ _ _ (core a))

theorem uniform : ∃ K d : ℕ, ∀ {q r t : ℕ} [NeZero q] {C S B Y : Type} [Fintype C] [Nonempty C]
    [DecidableEq C] {e : ZMod q ≃ C} {A : S → Vec r C → Result r B}
    {out : Option (Fin r × B × B) → Y} (P : Ports r t e A out), (machine P).cost ≤
      K*(r+t+P.cap+P.prepare.cost+P.adv.cost+P.splice.cost+P.finish.cost+1)^d := by
  obtain ⟨K,d,h⟩ := price
  refine ⟨K,d,?_⟩
  intro q r t _ C S B Y _ _ _ e A out P
  exact h ⟨r,t,P.cap,P.prepare,P.adv,P.splice,P.finish⟩

end Foundations.ConversationForkTape
