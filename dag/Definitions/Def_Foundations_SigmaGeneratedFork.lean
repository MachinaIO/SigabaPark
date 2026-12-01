import Definitions.Def_Foundations_IDWitnessBudget
import Definitions.Def_Foundations_SigmaPerfectPassive
import Definitions.Def_Foundations_SigmaPublicSampler

/-! # Repeated eavesdropping impersonation implies generated-key inversion
Boneh–Shoup, Lemma 19.17. An original four-channel attacker runs with a bank of
publicly simulated honest conversations. The final inverter receives the raw
public key and samples its own coins. Its advantage squares the average
impersonation probability over generated keys. -/
namespace Foundations.SigmaGeneratedFork
open SigabaNeo Cslib SigmaProtocol IDHostCircuit IDBudgetPoly
structure Instance where
  R : Relation
  p : Params
  J : Impl sig
  d : ID.Params
  I : Impl ID.sig
  r : ℕ
  Y : ℕ
  A : Machine 4
def simArgs (i : Instance) : SigmaVariableCost.Args :=
  ⟨i.J,i.I,i.A,paramsWord i.R i.p,(ID.paramsWord i.d).length,i.Y,i.p.chalLen⟩
noncomputable def sampler (i : Instance) := SigmaVariableCost.sampler (simArgs i)
noncomputable def job (i : Instance) : IDWitnessBudget.Job := ⟨i.R,i.p,i.J,i.d,i.I,i.A,i.r,sampler i⟩
noncomputable def size (i : Instance) := IDGeneratedBudget.size (IDWitnessBudget.base (job i))+
  (paramsWord i.R i.p).length+(i.J.machine Alg.extract).cost+SigmaVariableCost.size (simArgs i)
theorem cost : ∃ K d : ℕ,∀ i : Instance,(IDPublicWitness.build i.r i.R i.p i.J i.d i.I i.A (sampler i)).cost≤K*(size i+1)^d := by
  have s : Poly size (fun i => SigmaVariableCost.size (simArgs i)) := by apply linear;intro i;unfold size;omega
  obtain ⟨B,e,F⟩ := SigmaPublicSampler.uniform
  have f := ((const B).mul ((s.add (const 1)).pow e)).of_le (fun i => F (simArgs i))
  have plain : Poly size (fun i => IDGeneratedBudget.size (IDWitnessBudget.base (job i))+
    (paramsWord i.R i.p).length+(i.J.machine Alg.extract).cost) := by apply linear;intro i;unfold size;omega
  have price : Poly size (fun i => IDWitnessBudget.size (job i)) := (plain.add f).of_le (by
    intro i;simp only [IDWitnessBudget.size,job,sampler];omega)
  obtain ⟨K,d,G⟩ := IDWitnessBudget.uniform
  exact ((const K).mul ((price.add (const 1)).pow d)).of_le (fun i => G (job i))
theorem reduction : ∃ K d : ℕ,∀ (i : Instance) (x : W → i.R.X) (y : W → i.R.Y) (keep : W → W → W),
    SpecialSound i.R i.p i.J → SpecialHVZK i.R i.p i.J →
    (∀ a∈(ID.gen i.d i.I).support,i.R.rel (x a.2) (y a.1) ∧ a.1.length=i.Y ∧ i.R.encY (y a.1)=a.1) →
    (∀ a∈(ID.gen i.d i.I).support,IDTranscript.transcript i.d i.I a.1 a.2=
      (convLaw i.p i.J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2])) →
    (∀ a∈(ID.gen i.d i.I).support,IDDirectBridge.Laws i.d i.I i.p.chalLen a.1 (keep a.1) (Accepting i.p i.J (y a.1))) →
    ∃ B : Machine,B.cost≤K*(size i+1)^d ∧
      let ε := ((IDRepeatedHost.real i.r i.d i.I i.A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true).toReal
      ε^2/i.r-ε/2^i.p.chalLen≤(IDPublicWitness.oneWay i.R i.d i.I y B true).toReal := by
  obtain ⟨K,d,price⟩ := cost
  refine ⟨K,d,?_⟩
  intro i x y keep ss hz keys views laws
  refine ⟨_,price i,IDPublicWitness.security i.r i.R i.p i.J ss i.d i.I i.A (sampler i) y keep
    (fun a ha => (keys a ha).2.2) laws ?_⟩
  intro a ha
  have hk := keys a ha
  have h := SigmaPerfectPassive.sampled i.R i.p i.J i.d hz (x a.2) (y a.1) hk.1
  dsimp only at h
  rw [hk.2.2,hk.2.1,←views a ha] at h
  exact h
end Foundations.SigmaGeneratedFork
