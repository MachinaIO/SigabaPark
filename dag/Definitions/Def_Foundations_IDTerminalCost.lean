import Definitions.Def_Foundations_IDNormalizedCost
import Definitions.Def_Foundations_IDTerminalMachine
/-! # Uniform cost of recovering the final verifier state from the original adversary
The larger internal query clock covers the synthetic terminal request. The
output capacity uses the original session parameters, avoiding a circular bound. -/
namespace Foundations.IDTerminalCost
open SigabaNeo MerkleBounds IDNormalizedPorts IDNormalizedCost IDTerminalPorts
abbrev z := IDNormalizedCost.size
private theorem liftPoly {α β : Type} {a : α → ℕ} {b f : β → ℕ} (v : α → β)
    (hb : Poly a (fun i => b (v i))) (hf : Poly b f) : Poly a (fun i => f (v i)) := by
  obtain ⟨K,d,G⟩ := hf
  exact ((const K).mul ((hb.add (const 1)).pow d)).of_le fun i => G _
private theorem capacity : Poly z (fun i => room i.k) := IDNormalizedCost.param.1.of_le (by intro i;unfold room stateSize;omega)
noncomputable def wideJob (i : Job) : Job := ⟨wide i.k i.A,i.A,i.vk,i.ts,i.key,i.supply⟩
private theorem base : Poly z (fun i => (IDTerminalState.driver i.A (room i.k)).cost) := by
  have a : Poly z (fun i => i.A.cost) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  have t := a.of_le (f:=fun i => i.A.time) (fun _ => Nat.le_add_right ..)
  exact ((capacity.add (const 29)).mul (((const 2).mul ((t.add (const 2)).pow 2)).mul a)).of_le (fun i =>
    (OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost i.A)))
private theorem timeCost {n : ℕ} (A : Machine n) : A.time≤A.cost := Nat.le_add_right ..
attribute [local irreducible] IDTerminalState.driver
private theorem enlarged : Poly z (fun i => z (wideJob i)) := by
  have t := base.of_le (f:=fun i => (IDTerminalState.driver i.A (room i.k)).time) (fun i => timeCost _)
  exact ((linear (z:=z) (f:=z) (fun i => Nat.le_succ _) : Poly z z).add t).of_le (by intro i;simp only [z,IDNormalizedCost.size,wideJob,wide];omega)
private theorem fee (ch : Fin 5) : Poly z (fun i => (D (wideJob i).k ch).cost) ∧
    Poly z (fun i => (P (wideJob i).k (room i.k) ch).cost) := by
  induction ch using Fin.lastCases with
  | cast ch =>
    obtain ⟨a,b⟩ := IDNormalizedCost.processor ch
    simpa only [D,P,Fin.lastCases_castSucc] using And.intro (liftPoly wideJob enlarged a) (liftPoly wideJob enlarged b)
  | last =>
    simp only [D,P,Fin.lastCases_last]
    have n := liftPoly wideJob enlarged IDNormalizedCost.param.2.1
    obtain ⟨K,d,G⟩ := IDTerminalPorts.read.cost
    exact ⟨const _,((const K).mul (((n.add capacity).add (const 1)).pow d)).of_le
      (fun i => ((IDTerminalPorts.read.gate _).cost).trans (G ⟨N (wideJob i).k,room i.k⟩))⟩
attribute [local irreducible] D P pre post
set_option maxHeartbeats 600000 in
set_option maxRecDepth 2500 in
theorem uniform : ∃ K d : ℕ,∀ i : Job,(IDTerminalPorts.machine i.k i.A i.vk i.ts).cost≤K*(z i+1)^d := by
  let a := fun i => (wideJob i).k
  let w := fun i : Job => IDCheckedRegisters.store i.vk (IDSessionResume.initial i.k.r i.k.h i.ts)
  have ws : Poly z (fun i => (w i).length) := IDNormalizedCost.param.1.of_le fun i =>
    stateFit i.k _ _ i.key (IDSessionSpace.fresh _ _ _ _ _ i.supply)
  have sum (s : Finset (Fin 5)) : Poly z (fun i => ∑ ch ∈ s,((D (a i) ch).cost+(P (a i) (room i.k) ch).cost)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (z:=z) 0)
    | insert j s hj ih => simpa only [Finset.sum_insert hj] using (((fee j).1.add (fee j).2).add ih)
  have ff := sum Finset.univ
  have pc := liftPoly wideJob enlarged (IDNormalizedCost.processor 0).1
  have c : Poly z (fun i => (family (a i) (room i.k)).carrier.cost) :=
    (pc.add ff).of_le fun i => carrier_fee (pre (a i) 0) (D (a i)) (P (a i) (room i.k))
  have u : Poly z (fun i => i.k.U) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  have h : Poly z (fun i => i.k.h) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  have l := (((u.add ((const 2).mul h)).add (const 4)).add capacity)
  have s := liftPoly wideJob enlarged IDNormalizedCost.param.1
  let job := fun i : Job => (⟨IDTerminalState.driver i.A (room i.k),family (a i) (room i.k),w i,IDNormalizedWrapper.L (a i)+room i.k⟩ : IDWholeCost.Job 5 1)
  have total : Poly z (fun i => IDWholeCost.size (job i)) := by
    dsimp only [IDWholeCost.size,IDWholeCost.fees,job,family]
    exact ((((((base.add c).add ff).add ws).add l).add h).add s)
  obtain ⟨K,d,G⟩ := IDWholeCost.uniform 5 1
  exact ((const K).mul ((total.add (const 1)).pow d)).of_le fun i => G (job i)
end Foundations.IDTerminalCost
