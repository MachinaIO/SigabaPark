import Definitions.Def_Foundations_IDRuntimeWrapper
/-! # Uniform cost of bootstrapping from the public input
The exponent is fixed for the protocol's channel counts. Costs include the
initializer, the original adversary, and every pre- and postprocessor. -/
namespace Foundations.IDRuntimeCost
open SigabaNeo MerkleBounds IDRawWrapper IDHostCircuit
structure Job (n m : ℕ) where
  c : Code n m
  M : Machine
  N : ℕ
  A : Machine n
  op : Fin m
def fees {n m : ℕ} (c : Code n m) := ∑ j,((c.pre j).cost+(c.post j).cost)
def size {n m : ℕ} (i : Job n m) := i.A.cost+i.M.cost+i.N+i.c.lim+fees i.c
private theorem cleanFee : ∃ K d : ℕ,∀ M : Machine,(IDRawPorts.clean M).cost≤K*(M.cost+1)^d := by
  let z := fun M : Machine => M.cost
  have a : Poly z z := linear (fun _ => by omega)
  have t := a.of_le (f:=fun M => M.time) (fun M => Nat.le_add_right ..)
  obtain ⟨K,d,h⟩ := IDRawPorts.sanitizer.cost
  have p := ((const K).mul ((t.add (const 1)).pow d)).of_le
    (fun M => (IDRawPorts.sanitizer.gate M.time).cost.trans (h _))
  exact (((const 500000).mul a).mul p).of_le (fun M => Machine.cost_andThenLin_le_mul M (IDRawPorts.sanitizer.gate M.time).M)
theorem uniform (n m : ℕ) : ∃ K d : ℕ,∀ i : Job n m,
    (IDRuntimeWrapper.machine i.c i.M i.N i.op i.A).cost≤K*(size i+1)^d := by
  let C := fun i : Job n m => IDRuntimeWrapper.startup i.c i.M i.N i.op
  let z := @size n m
  have a : Poly z (fun i => i.A.cost) := linear (by intro i;unfold z size;omega)
  have b : Poly z (fun i => i.M.cost) := linear (by intro i;unfold z size;omega)
  have v : Poly z (fun i => i.N) := linear (by intro i;unfold z size;omega)
  have l : Poly z (fun i => i.c.lim) := linear (by intro i;unfold z size;omega)
  have g : Poly z (fun i => fees i.c) := linear (by intro i;unfold z size;omega)
  have cost (j : Fin n) (i : Job n m) := Finset.single_le_sum (f:=fun k => (i.c.pre k).cost+(i.c.post k).cost)
    (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  have raw (o : Fin (n+1)) : Poly z (fun i => ((C i).pre o).cost) ∧ Poly z (fun i => ((C i).post o).cost) := by
    induction o using Fin.lastCases with
    | last =>
      obtain ⟨K,d,H⟩ := IDSeedPort.price
      simp only [C,IDRuntimeWrapper.startup,Fin.lastCases_last]
      exact ⟨const _,((const K).mul (((b.add v).add (const 1)).pow d)).of_le (fun i => H _ _)⟩
    | cast o =>
      simp only [C,IDRuntimeWrapper.startup,Fin.lastCases_castSucc]
      exact ⟨g.of_le (fun i => (Nat.le_add_right ..).trans (cost o i)),g.of_le (fun i => (Nat.le_add_left ..).trans (cost o i))⟩
  obtain ⟨K,d,H⟩ := cleanFee
  have both (o : Fin (n+1)) : Poly z (fun i => (IDRawPorts.clean ((C i).pre o)).cost+((C i).post o).cost) :=
    (((const K).mul (((raw o).1.add (const 1)).pow d)).of_le (fun i => H _)).add (raw o).2
  have sum (s : Finset (Fin (n+1))) : Poly z (fun i => ∑ j∈s,((IDRawPorts.clean ((C i).pre j)).cost+((C i).post j).cost)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (z:=z) 0)
    | insert o s ho ih => simpa only [Finset.sum_insert ho] using ((both o).add ih)
  have f := sum Finset.univ
  have t : Poly z (fun i => budget (C i)) := f.of_le (fun i => Finset.sum_le_sum
    (fun j _ => (show ((C i).post j).time≤((C i).post j).cost from Nat.le_add_right ..).trans (Nat.le_add_left ..)))
  have car := ((const (GlueP.wordMP []).cost).add f).of_le (fun i => IDNormalizedCost.carrier_fee (GlueP.wordMP [])
    (fun o => IDRawPorts.clean ((C i).pre o)) (C i).post)
  have atime := a.of_le (f:=fun i => i.A.time) (fun i => Nat.le_add_right ..)
  have ac := (((const 2).mul ((atime.add (const 2)).pow 2)).mul a).of_le (fun i => ThresholdOracleClock.cost i.A)
  have driver := ((((const 2).mul v).add (const 39)).mul ac).of_le
    (fun i => InSubmit.cost_submit_le (ThresholdOracleClock.machine i.A) i.N)
  let job := fun i : Job n m => (⟨IDRuntimeWrapper.driver i.A i.N,ready (C i) 0,[],budget (C i)⟩ : IDWholeCost.Job (n+1) m)
  have bound : Poly z (fun i => IDWholeCost.size (job i)) := by
    dsimp only [job,IDWholeCost.size,IDWholeCost.fees,ready,List.length_nil]
    exact ((((((driver.add car).add f).add (const 0)).add t).add l).add ((const 0).add t))
  obtain ⟨L,e,F⟩ := IDWholeCost.uniform (n+1) m
  exact ((const L).mul ((bound.add (const 1)).pow e)).of_le (fun i => F (job i))
end Foundations.IDRuntimeCost
