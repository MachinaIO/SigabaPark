import Definitions.Def_Foundations_IDWholeRelay
import Definitions.Def_Foundations_IDSessionCost
import Definitions.Def_Foundations_HashSign_SCostKit
/-! # Full machine cost of resuming a fixed number of source channels
The polynomial charges the original adversary, all pre- and postprocessors,
the carrier tape alphabet, the initial state and all reply and state bounds. -/
namespace Foundations.IDWholeCost
open SigabaNeo Cslib Turing EtMR MRoutine MerkleBounds IDWholeRelay
structure Job (n m : ℕ) where
  A : Machine n
  p : Ports n m
  ws : W
  L : ℕ
def fees {n m : ℕ} (p : Ports n m) := ∑ o,((p.pre o).cost+(p.post o).cost)
def size {n m : ℕ} (i : Job n m) := i.A.cost+i.p.carrier.cost+fees i.p+i.ws.length+i.L+i.p.limit+i.p.stateCap
variable {n m : ℕ}
private theorem localBounds (o : Fin n) :
    Poly (size (m:=m)) (fun i => (i.p.pre o).cost) ∧ Poly (size (m:=m)) (fun i => (i.p.post o).cost) := by
  have one (i : Job n m) : (i.p.pre o).cost+(i.p.post o).cost≤fees i.p :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((i.p.pre j).cost+(i.p.post j).cost)) (Finset.mem_univ o)
  constructor <;> apply linear <;> intro i <;> have := one i <;> unfold size <;> omega
private theorem portBudget (o : Fin n) :
    Poly (size (m:=m)) (fun i => (family i.p i.A.time o).time+Fintype.card (family i.p i.A.time o).State) := by
  let z := @size n m
  have A : Poly z (fun i => i.A.time) := linear (by intro i;unfold z size;have := Nat.le_add_right i.A.time i.A.descLen;change i.A.time ≤ i.A.cost at this;omega)
  have S : Poly z (fun i => i.p.stateCap) := linear (by intro i;unfold z size;omega)
  have L : Poly z (fun i => i.p.limit) := linear (by intro i;unfold z size;omega)
  obtain ⟨d,p⟩ := localBounds (m:=m) o
  have dt := d.of_le (f:=fun i => (i.p.pre o).time) (fun i => Nat.le_add_right _ _)
  have pt := p.of_le (f:=fun i => (i.p.post o).time) (fun i => Nat.le_add_right _ _)
  let B := fun (i : Job n m) => IDSessionEngine.width (i.p.pre o) (i.p.post o) i.A.time i.p.stateCap i.p.limit
  have b : Poly z B := (const 12).mul (((((A.add S).add L).add dt).add pt).add (const 1))
  let t := fun (i : Job n m) => IDSessionCost.time (i.p.pre o) (i.p.post o) i.A.time (B i) i.p.limit
  let s := fun (i : Job n m) => IDSessionCost.states (i.p.pre o) (i.p.post o) i.A.time (B i) i.p.limit
  have total : Poly z (fun i => t i+s i) := by
    dsimp only [t,s,IDSessionCost.time,IDSessionCost.states,takeTime]
    repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  apply total.of_le
  intro i
  have rr := IDSessionCost.resources i.p.carrier (i.p.pre o) (i.p.post o) (i.p.preFit o) (i.p.postFit o)
    (i.p.port o) i.A.time i.p.stateCap i.p.limit
  exact Nat.add_le_add rr.1 rr.2
noncomputable def units (i : Job n m) := 1+i.ws.length+i.L+3^(42+mTapes i.p.carrier)+
  ∑ o,((family i.p i.A.time o).time+Fintype.card (family i.p i.A.time o).State)
private theorem unitsPoly : Poly (@size n m) units := by
  let z := @size n m
  have c : Poly z (fun i => i.p.carrier.cost) := linear (by intro i;unfold z size;omega)
  have tape : Poly z (fun i => 3^(42+mTapes i.p.carrier)) := ((const (3^45)).mul (c.pow 2)).of_le (by
    intro i
    rw [show 42+mTapes i.p.carrier=45+(i.p.carrier.tapes+i.p.carrier.tapes) by unfold mTapes;omega,pow_add,pow_add,←sq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (GGMRoutine.pow_tapes_le' _) _))
  have sum (s : Finset (Fin n)) : Poly z (fun i => ∑ o ∈ s,((family i.p i.A.time o).time+Fintype.card (family i.p i.A.time o).State)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (z:=z) 0)
    | insert j s fresh ih => simpa only [Finset.sum_insert fresh] using ((portBudget (m:=m) j).add ih)
  have w : Poly z (fun i => i.ws.length) := linear (by intro i;unfold z size;omega)
  have l : Poly z (fun i => i.L) := linear (by intro i;unfold z size;omega)
  exact ((((const 1).add w).add l).add tape).add (sum Finset.univ)
theorem uniform (n m : ℕ) : ∃ K d : ℕ,∀ i : Job n m,(wrapper i.p i.A i.ws i.L).cost ≤ K*(size i+1)^d := by
  let z := @size n m
  have u := unitsPoly (n:=n) (m:=m)
  have F : Poly z (fun i => HashSignS.factK n m (units i)) := by
    unfold HashSignS.factK
    repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have a : Poly z (fun i => i.A.cost) := linear (by intro i;unfold z size;omega)
  apply (F.mul a).of_le
  intro i
  let H := family i.p i.A.time
  let V := ∑ o,((H o).time+Fintype.card (H o).State)
  have e : V=clock i.p i.A.time+∑ o,Fintype.card (H o).State := Finset.sum_add_distrib
  have lim : units i=1+i.ws.length+i.L+3^(42+mTapes i.p.carrier)+V := rfl
  rw [e] at lim
  have sizes : (∑ o,Fintype.card (H o).State) ≤ units i := by
    calc _ ≤ clock i.p i.A.time+(∑ o,Fintype.card (H o).State) := Nat.le_add_left _ _
         _ ≤ units i := by rw [←e];exact Nat.le_add_left _ _
  have tt : clock i.p i.A.time ≤ units i := by
    calc _ ≤ clock i.p i.A.time+(∑ o,Fintype.card (H o).State) := Nat.le_add_right _ _
         _ ≤ units i := by rw [←e];exact Nat.le_add_left _ _
  have pieces : i.ws.length ≤ units i ∧ i.L ≤ units i ∧ 3^(42+mTapes i.p.carrier) ≤ units i := by
    unfold units
    constructor
    · exact (((Nat.le_add_left i.ws.length 1).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    constructor
    · exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    · exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have bound := HashSignS.factor_gen H (clock i.p i.A.time) i.L i.ws.length (units i) 1
    (by decide) (by simpa using sizes) (by simpa using tt) (by simpa using pieces.2.1) pieces.1 (by simpa using pieces.2.2)
  simp only [one_pow,Nat.mul_one] at bound
  exact (InlineFwd.cost_fwdMachine_le H i.A i.ws _ i.L).trans (Nat.mul_le_mul_right _ bound)
end Foundations.IDWholeCost
