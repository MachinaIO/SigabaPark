import Definitions.Def_Foundations_SigmaGeneratedFork

open Foundations
open SigabaNeo Cslib SigmaProtocol IDHostCircuit IDBudgetPoly
open Foundations.SigmaGeneratedFork

/-- Boneh–Shoup, Lemma 19.17. An original four-channel attacker runs with a bank of publicly simulated honest conversations. The final inverter receives the raw public key and samples its own coins. Its advantage squares the average impersonation probability over generated keys. -/
theorem Foundations.SigmaGeneratedFork.repeated_inversion : ∃ K d : ℕ,∀ (i : Instance) (x : W → i.R.X) (y : W → i.R.Y) (keep : W → W → W),
    SpecialSound i.R i.p i.J → SpecialHVZK i.R i.p i.J →
    (∀ a∈(ID.gen i.d i.I).support,i.R.rel (x a.2) (y a.1) ∧ a.1.length=i.Y ∧ i.R.encY (y a.1)=a.1) →
    (∀ a∈(ID.gen i.d i.I).support,IDTranscript.transcript i.d i.I a.1 a.2=
      (convLaw i.p i.J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2])) →
    (∀ a∈(ID.gen i.d i.I).support,IDDirectBridge.Laws i.d i.I i.p.chalLen a.1 (keep a.1) (Accepting i.p i.J (y a.1))) →
    ∃ B : Machine,B.cost≤K*(size i+1)^d ∧
      let ε := ((IDRepeatedHost.real i.r i.d i.I i.A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true).toReal
      ε^2/i.r-ε/2^i.p.chalLen≤(IDPublicWitness.oneWay i.R i.d i.I y B true).toReal := by
  sorry
