import Definitions.Def_Foundations_IDPublicPost
/-! # Cost of postprocessing a live, one-channel oracle machine -/
namespace Foundations.IDPublicPostCost
open SigabaNeo IDPublicPost IDHostCircuit MerkleBounds
private theorem tc {n} (M : Machine n) : M.time≤M.cost := Nat.le_add_right .. 
private theorem a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
private theorem m : Poly size (fun i => i.M.cost) := linear (by intro i;unfold size;omega)
private theorem h : Poly size Job.h := linear (by intro i;unfold size;omega)
private theorem drive : Poly size (fun i => (driver i).cost) :=
  (((m.of_le (fun i => tc i.M)).add (const 29)).mul (((const 2).mul (((a.of_le (fun i => tc i.A)).add (const 2)).pow 2)).mul a)).of_le
    (fun i => (OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost i.A)))
attribute [local irreducible] driver capture send answer wrap
private theorem liftWire (w : Wire IDNativeOutput.raw) {f : Job → ℕ} (p : Poly size f) : Poly size (fun i => ((w.gate (f i)).M).cost) := by
  obtain ⟨K,d,G⟩ := w.cost
  exact ((const K).mul ((p.add (const 1)).pow d)).of_le fun i => (w.gate _).cost.trans (G _)
private theorem localFee (ch : Fin 2) : Poly size (fun i => (D i ch).cost) ∧ Poly size (fun i => (P i ch).cost) := by
  have b : Poly size (fun i => width (driver i).time i.h) := (const 8).mul (((drive.of_le fun i => tc _).add h).add (const 1))
  fin_cases ch
  · exact ⟨liftWire send b,liftWire answer b⟩
  · have pp := (((const 500000).mul m).mul (liftWire wrap (m.of_le fun i => tc _))).of_le (fun i => Machine.cost_andThenLin_le_mul i.M _)
    exact ⟨(const (GlueP.wordMP []).cost),(((const 500000).mul (liftWire capture b)).mul pp).of_le (fun i => Machine.cost_andThenLin_le_mul _ _)⟩
attribute [local irreducible] D P
theorem uniform : ∃ K d : ℕ,∀ i : Job,(machine i).cost≤K*(size i+1)^d := by
  have sum (s : Finset (Fin 2)) : Poly size (fun i => ∑ j ∈ s,((D i j).cost+(P i j).cost)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (z:=size) 0)
    | insert j s hj ih => simpa only [Finset.sum_insert hj] using (((localFee j).1.add (localFee j).2).add ih)
  have ff := sum Finset.univ
  have c : Poly size (fun i => (ports i).carrier.cost) := ((localFee 0).1.add ff).of_le fun i =>
    IDNormalizedCost.carrier_fee (D i 0) (D i) (P i)
  let job := fun i : Job => (⟨driver i,ports i,[],i.M.time+i.h⟩ : IDWholeCost.Job 2 1)
  have z : Poly size (fun i => IDWholeCost.size (job i)) := by
    dsimp only [IDWholeCost.size,job,ports,IDWholeCost.fees,List.length_nil]
    exact ((((((drive.add c).add ff).add (const 0)).add ((m.of_le fun i => tc _).add h)).add h).add (const 0))
  obtain ⟨K,d,G⟩ := IDWholeCost.uniform 2 1
  exact ((const K).mul ((z.add (const 1)).pow d)).of_le fun i => G (job i)
end Foundations.IDPublicPostCost
