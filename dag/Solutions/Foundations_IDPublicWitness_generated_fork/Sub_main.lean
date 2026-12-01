import Definitions.Def_Foundations_IDPublicWitness

open Foundations
open SigabaNeo Cslib SigmaProtocol IDHostCircuit IDNormalizedPorts
open Foundations.IDPublicWitness

/-- Boneh–Shoup, Lemma 19.17. The compiled inverter constructs the ID and Sigma headers on tape, generates transcripts before impersonation and performs the two-pass extraction. The square is taken after honest key generation. -/
theorem solution (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (sim : ∀ k∈(ID.gen d I).support,M.run (IDRelayGame.input d k.1)=IDTranscript.transcript d I k.1 k.2) :
    let ε := ((IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true).toReal
    ε^2/r-ε/2^p.chalLen≤(oneWay R d I y (build r R p J d I A M) true).toReal := by
  exact security r R p J ss d I A M y keep keys laws sim
