import Definitions.Def_Foundations_IDDirectGeneratedClient
/-! # Uniform cost of generic direct impersonation extraction
The cost uses the original three-channel attacker and the honest protocol algorithms. -/
namespace Foundations.IDDirectGeneratedPrice
open SigabaNeo Cslib SigmaProtocol IDHostCircuit IDDirectGeneratedFork
theorem cost : ∃ K d : ℕ,∀ i : Instance,(machine i).cost≤K*(IDWitnessBudget.size (job i)+1)^d := by
  obtain ⟨K,d,F⟩ := IDWitnessBudget.uniform
  exact ⟨K,d,fun (i : Instance) => F (job i)⟩
noncomputable def size (i : Instance) := i.A.cost+i.p.chalLen+(ID.paramsWord i.d).length+
  (paramsWord i.R i.p).length+(i.J.machine Alg.extract).cost+(i.I.machine ID.Alg.gen).cost+
  (i.I.machine ID.Alg.verify1).cost+(i.I.machine ID.Alg.verify2).cost+
  (i.I.machine ID.Alg.prove1).cost+(i.I.machine ID.Alg.prove2).cost
open IDBudgetPoly
private theorem samplerFee : Poly size (fun (i : Instance) => (IDDirectPublicViews.sampler i.p.chalLen).cost) := by
  have h : Poly size (fun (i : Instance) => i.p.chalLen) := by apply linear;intro v;unfold size;omega
  have coins : Poly size (fun (i : Instance) => (SigmaORView.coins i.p.chalLen).bound) :=
    (const GGMHM.KM).mul ((((const 3).mul h).add (const 2)).pow 2)
  obtain ⟨C,e,P⟩ := IDDirectPublicViews.packet.cost
  have pack := ((const C).mul ((h.add (const 1)).pow e)).of_le (fun (i : Instance) =>
    (IDDirectPublicViews.packet.gate i.p.chalLen).cost.trans (P _))
  let boot := GlueP.wordMP []
  have start := (((const 500000).mul (const boot.cost)).mul (coins.of_le (fun (i : Instance) => (SigmaORView.coins i.p.chalLen).cost))).of_le
    (fun (i : Instance) => Machine.cost_andThenLin_le_mul boot (SigmaORView.coins i.p.chalLen).M)
  exact (((const 500000).mul start).mul pack).of_le (fun (i : Instance) => Machine.cost_andThenLin_le_mul ..)
theorem uniform : ∃ K d : ℕ,∀ i : Instance,(machine i).cost≤K*(size i+1)^d := by
  have a : Poly size (fun (i : Instance) => i.A.cost) := by apply linear;intro v;unfold size;omega
  have limit : Poly size (fun (i : Instance) => IDHonestReply.limit i.I) := by
    have c : Poly size (fun (i : Instance) => (i.I.machine ID.Alg.prove1).time+(i.I.machine ID.Alg.verify1).time+
        (i.I.machine ID.Alg.prove2).time) := by apply linear;intro v;unfold size Machine.cost;omega
    exact ((const 2).mul c).add (const 5)
  obtain ⟨D,b,F⟩ := IDDirectSlotCost.uniform
  have B : Poly size (fun v => (client v).cost) :=
    ((const D).mul (((a.add limit).add (const 1)).pow b)).of_le fun v => F _ _
  have tail : Poly size (fun (i : Instance) => i.p.chalLen+(ID.paramsWord i.d).length+(i.I.machine ID.Alg.gen).cost+
    (i.I.machine ID.Alg.verify1).cost+(i.I.machine ID.Alg.verify2).cost+
    (paramsWord i.R i.p).length+(i.J.machine Alg.extract).cost) := by apply linear;intro v;unfold size;omega
  have total : Poly size (fun (i : Instance) => IDWitnessBudget.size (job i)) :=
    (((((B.add tail).add samplerFee).add (const (GlueP.wordMP (encodeTuple [[],[]])).cost)).add
      (const (GlueP.wordMP (encodeTuple [[]])).cost)).add (const 1)).of_le (by
        intro i
        change _≤_
        dsimp only [IDWitnessBudget.size,IDWitnessBudget.base,IDGeneratedBudget.size,job]
        change (client i).cost+1+_+_+_+(GlueP.wordMP (encodeTuple [[],[]])).cost+_+
          (GlueP.wordMP (encodeTuple [[]])).cost+_+_+_+_≤_
        rw [show ((IDDirectPublicViews.protocol i.I).machine ID.Alg.gen).cost=(i.I.machine ID.Alg.gen).cost from rfl,
          show ((IDDirectPublicViews.protocol i.I).machine ID.Alg.verify1).cost=(i.I.machine ID.Alg.verify1).cost from rfl,
          show ((IDDirectPublicViews.protocol i.I).machine ID.Alg.verify2).cost=(i.I.machine ID.Alg.verify2).cost from rfl]
        omega)
  obtain ⟨C,e,G⟩ := cost
  exact ((const C).mul ((total.add (const 1)).pow e)).of_le fun (i : Instance) => G i
end Foundations.IDDirectGeneratedPrice
