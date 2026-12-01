import Definitions.Def_Foundations_SigmaActiveGeneratedBridge
import Definitions.Def_Foundations_SigmaActiveFiveCost
/-! # Uniform cost of generated-key extraction with an installed active prover bank
The polynomial separately charges both installed prover ports, their storage
and reply budgets, the five-channel adversary and the underlying algorithms. -/
namespace Foundations.SigmaActiveGeneratedPrice
open SigabaNeo Cslib SigmaProtocol IDBudgetPoly
structure Input where
  R : Relation
  p : Params
  J : Impl sig
  d : ID.Params
  I : Impl ID.sig
  v : SigmaActiveFive.Parts
  N : ℕ
  L : ℕ
  A : Machine 5
noncomputable def job (i : Input) : IDDirectGeneratedFork.Instance :=
  ⟨i.R,i.p,i.J,i.d,i.I,SigmaActiveGeneratedBridge.client i.A i.v i.N i.L⟩
noncomputable def alg (i : Input) := IDDirectGeneratedFork.machine (job i)
def ports (i : Input) := i.v.start.cost+i.v.answer.cost+i.N+i.L+i.A.cost
noncomputable def rest (i : Input) := i.p.chalLen+(ID.paramsWord i.d).length+(paramsWord i.R i.p).length+
  (i.J.machine Alg.extract).cost+(i.I.machine ID.Alg.gen).cost+(i.I.machine ID.Alg.verify1).cost+
  (i.I.machine ID.Alg.verify2).cost+(i.I.machine ID.Alg.prove1).cost+(i.I.machine ID.Alg.prove2).cost
noncomputable def size (i : Input) := ports i + rest i
theorem uniform : ∃ K d : ℕ,∀ i : Input,(alg i).cost≤K*(size i+1)^d := by
  have s : Poly size ports := by apply linear;intro i;unfold size;omega
  have t : Poly size rest := by apply linear;intro i;unfold size;omega
  obtain ⟨k,e,E⟩ := SigmaActiveFiveCost.uniform
  have a : Poly size (fun i => (job i).A.cost) := ((const k).mul ((s.add (const 1)).pow e)).of_le
    (fun i => E i.v i.N i.L i.A false)
  have price : Poly size (fun i => IDDirectGeneratedPrice.size (job i)) := (a.add t).of_le (by
    intro i
    change _≤(job i).A.cost+rest i
    unfold IDDirectGeneratedPrice.size rest
    dsimp only [job]
    omega)
  obtain ⟨K,d,H⟩ := IDDirectGeneratedPrice.uniform
  exact ((const K).mul ((price.add (const 1)).pow d)).of_le (fun i => H (job i))
end Foundations.SigmaActiveGeneratedPrice
