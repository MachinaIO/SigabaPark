import Definitions.Def_Foundations_SigmaGeneratedExperiment

open Foundations
open SigabaNeo Cslib SigmaProtocol IDHostCircuit SigmaGeneratedFork
open Foundations.SigmaGeneratedExperiment

/-- The same generated keys are used for impersonation and inversion. The public parameters and key are delivered according to Attack Game 19.2. -/
theorem Foundations.SigmaGeneratedExperiment.standard_inversion : ∃ K d : ℕ,∀ (i : Instance) (o : OneWayKeyGen.Params) (x : W → i.R.X) (y : W → i.R.Y) (keep : W → W → W),
    SpecialSound i.R i.p i.J → SpecialHVZK i.R i.p i.J →
    (∀ a∈(ID.gen i.d i.I).support,i.R.rel (x a.2) (y a.1) ∧ a.1.length=i.Y ∧ i.R.encY (y a.1)=a.1) →
    (∀ a∈(ID.gen i.d i.I).support,IDTranscript.transcript i.d i.I a.1 a.2=
      (convLaw i.p i.J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2])) →
    (∀ a∈(ID.gen i.d i.I).support,IDDirectBridge.Laws i.d i.I i.p.chalLen a.1 (keep a.1) (Accepting i.p i.J (y a.1))) →
    ∃ B : Machine,B.cost≤K*(inputSize i o+1)^d ∧
      let ε := ((IDRepeatedHost.real i.r i.d i.I i.A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true).toReal
      ε^2/i.r-ε/2^i.p.chalLen≤prob (OneWayKeyGen.owExp i.R o (IDOneWayExperiment.generator i.d i.I) B) (fun a => OneWayKeyGen.InR i.R a.1 a.2) := by
  sorry
