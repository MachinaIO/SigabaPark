import Definitions.Def_Foundations_CommittedCompiledTest

/-! # Joint uniform cost of the adaptive one-DDH reduction -/
namespace Foundations.CommittedCompiledTest
open SigabaNeo MerkleBounds
structure Charges where
  cap : ℕ
  width : ℕ
  index : ℕ
  m : ℕ
  n : ℕ
  t : ℕ
  R : Machine
  S : Machine
  first : Machine
  arithmetic : Machine
  terminal : Machine

def Charges.size (x : Charges) := x.cap+x.width+x.m+x.n+x.t+x.R.cost+x.S.cost+x.first.cost+
  x.arithmetic.cost+x.terminal.cost

private noncomputable def price (a : Charges) :=
  let R := padrun 1 a.t a.cap a.R
  let S := padrun 2 a.t a.cap a.S
  let D := CommittedTerminal.machine a.cap a.t a.n a.m a.first a.arithmetic a.terminal
  (ConversationQueue.machine R S D (a.width+R.time+S.time) (min a.index a.m) (a.m-(a.index+1))).cost

private theorem poly : Poly Charges.size price := by
  let P := Poly Charges.size
  have c : P Charges.cap := linear (fun a => by unfold Charges.size;omega)
  have w : P Charges.width := linear (fun a => by unfold Charges.size;omega)
  have m : P Charges.m := linear (fun a => by unfold Charges.size;omega)
  have n : P Charges.n := linear (fun a => by unfold Charges.size;omega)
  have t : P Charges.t := linear (fun a => by unfold Charges.size;omega)
  have R : P (fun a => a.R.cost) := linear (fun a => by unfold Charges.size;omega)
  have S : P (fun a => a.S.cost) := linear (fun a => by unfold Charges.size;omega)
  have first : P (fun a => a.first.cost) := linear (fun a => by unfold Charges.size;omega)
  have ar : P (fun a => a.arithmetic.cost) := linear (fun a => by unfold Charges.size;omega)
  have term : P (fun a => a.terminal.cost) := linear (fun a => by unfold Charges.size;omega)
  have last := CommittedTerminal.poly c t n m first ar term
  obtain ⟨K,hK⟩ := SigmaVectorContinuation.uniform_cost
  have pad (k : ℕ) (M : Charges → Machine) (cost : P (fun a => (M a).cost)) :
      P (fun a => (padrun k a.t a.cap (M a)).cost) :=
    ((((const K).mul (c.add (const 1))).mul (((t.mul (const k)).add (const 1)).pow 4)).mul cost).of_le
      (fun a => hK ..)
  have r := pad 1 _ R
  have s := pad 2 _ S
  have rt := r.of_le (fun a => MLoop.time_le_cost (padrun 1 a.t a.cap a.R))
  have st := s.of_le (fun a => MLoop.time_le_cost (padrun 2 a.t a.cap a.S))
  have i := m.of_le (fun a => Nat.min_le_right a.index a.m)
  have j := m.of_le (fun a => Nat.sub_le a.m (a.index+1))
  obtain ⟨L,d,h⟩ := ConversationQueue.uniform
  exact ((const L).mul (((((((((w.add rt).add st).add i).add j).add r).add s).add last).add (const 1)).pow d)).of_le
    (fun _ => h ..)

open CommittedCircuit
theorem uniform : ∃ K d : ℕ, ∀ {q n m t : ℕ} [Fact q.Prime] {G V C S : Type} [Fintype G] [AddCommGroup G]
    [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
    {g : G} {ι : C ↪ ZMod q} {μ : PMF (First q n m V C S)} {D : S → Transcript q n m G V → PMF Bool}
    (P : Ports g ι μ D t) (i : Fin m), (ConversationNativeBound.tester (components P) i).cost ≤
    K*(P.cap+P.width+m+n+t+P.realArithmetic.cost+P.dummyArithmetic.cost+P.first.cost+
      (P.arithmetic i).cost+P.terminal.cost+1)^d := by
  obtain ⟨K,d,h⟩ := poly
  refine ⟨K,d,?_⟩
  intro q n m t _ G V C S _ _ _ _ _ _ _ g ι μ D P i
  let a : Charges := ⟨P.cap,P.width,i.val,m,n,t,P.realArithmetic,P.dummyArithmetic,P.first,P.arithmetic i,P.terminal⟩
  have e : min a.index a.m=i.val := Nat.min_eq_left i.isLt.le
  have b := h a
  unfold price at b
  rw [e] at b
  exact b

end Foundations.CommittedCompiledTest
