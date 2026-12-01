import Definitions.Def_Foundations_IDPublicNomination
import Definitions.Def_Foundations_IDRuntimeCost
/-! # Uniform cost of the public transcript bank and chronological nomination
The same polynomial charges both the public sampler and the original verifier
machines, and includes resumption and final extraction of the named response. -/
namespace Foundations.IDGeneratedNominationCost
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

private theorem sums (s : Finset (Fin 5)) : Poly z (fun i => ∑ ch ∈ s,((D (wideJob i).k ch).cost+(P (wideJob i).k (room i.k) ch).cost)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (z:=z) 0)
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (((fee j).1.add (fee j).2).add ih)
def size (v : Job × Machine) := z v.1+v.2.cost
private theorem liftBase {f : Job → ℕ} (h : Poly z f) : Poly size (fun i => f i.1) :=
  liftPoly Prod.fst (linear (by intro i;unfold size;omega)) h
attribute [local irreducible] D P IDRuntimeWrapper.machine IDInitialRegisters.machine IDPublicPost.machine
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
theorem terminal : ∃ K d : ℕ,∀ v : Job × Machine,(IDGeneratedTerminal.machine v.1.k v.1.A v.2).cost≤K*(size v+1)^d := by
  have cap : Poly z (fun i => IDGeneratedTerminal.cap i.k) := by
    have p : Poly z (fun i => (ID.paramsWord i.k.p).length) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
    have k : Poly z (fun i => i.k.keySize) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
    exact (((const 2).mul p).add ((const 2).mul k)).add (const 2)
  have r : Poly z (fun i => i.k.r) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  have a : Poly z (fun i => i.A.cost) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  have h : Poly z (fun i => i.k.h) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  have m : Poly size (fun i => i.2.cost) := linear (by intro i;unfold size;omega)
  let init := fun v : Job × Machine => (⟨v.2,IDGeneratedTerminal.cap v.1.k,v.1.A.time,v.1.k.r⟩ : IDInitialRegisters.Job)
  have initSize : Poly size (fun v => IDInitialRegisters.size (init v)) :=
    (((m.add (liftBase cap)).add (liftBase (a.of_le (fun i => timeCost i.A)))).add (liftBase r))
  have initFee := liftPoly (f:=fun i : IDInitialRegisters.Job => (IDInitialRegisters.machine i.M i.N i.Q i.r).cost) init initSize IDInitialRegisters.uniform
  let job := fun v : Job × Machine => (⟨IDRawTyped.code (family (wideJob v.1).k (room v.1.k)),
    IDInitialRegisters.machine v.2 (IDGeneratedTerminal.cap v.1.k) v.1.A.time v.1.k.r,
    IDGeneratedTerminal.cap v.1.k,IDTerminalState.driver v.1.A (room v.1.k),0⟩ : IDRuntimeCost.Job 5 1)
  have total : Poly size (fun v => IDRuntimeCost.size (job v)) :=
    (((((liftBase base).add initFee).add (liftBase cap)).add (liftBase h)).add (liftBase (sums Finset.univ)))
  obtain ⟨K,d,F⟩ := IDRuntimeCost.uniform 5 1
  exact ((const K).mul ((total.add (const 1)).pow d)).of_le (fun i => F (job i))
theorem uniform : ∃ K d : ℕ,∀ v : Job × Machine,(IDPublicNomination.machine v.1.k v.1.A v.2).cost≤K*(size v+1)^d := by
  have r : Poly z (fun i => i.k.r) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  have h : Poly z (fun i => i.k.h) := linear (by intro i;unfold z IDNormalizedCost.size;omega)
  obtain ⟨B,e,F⟩ := IDChronologicalNomination.nominate.cost
  have p : Poly z (fun i => (IDNamedClient.processor i.k).cost) :=
    ((const B).mul (((capacity.add r).add (const 1)).pow e)).of_le
      (fun i => (IDChronologicalNomination.nominate.gate _).cost.trans (F ⟨room i.k,i.k.r⟩))
  obtain ⟨K,d,G⟩ := IDPublicPostCost.uniform
  have t : Poly size (fun v => (IDGeneratedTerminal.machine v.1.k v.1.A v.2).cost) := terminal
  exact ((const K).mul ((((t.add (liftBase p)).add (liftBase h)).add (const 1)).pow d)).of_le fun v =>
    G ⟨IDGeneratedTerminal.machine v.1.k v.1.A v.2,IDNamedClient.processor v.1.k,v.1.k.h⟩
end Foundations.IDGeneratedNominationCost
