import Definitions.Def_Foundations_IDOneWayExperiment

open Foundations
open SigabaNeo Cslib SigmaProtocol IDHostCircuit
open Foundations.IDOneWayExperiment

/-- The honest identification generator supplies both relation words. A tape adapter reads the public key from the standard one-way challenge packet. -/
theorem Foundations.IDOneWayExperiment.attack_game (R : Relation) (p : OneWayKeyGen.Params) (d : ID.Params) (I : Impl ID.sig)
    (B : Machine) (y : W → R.Y) (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1) :
    prob (OneWayKeyGen.owExp R p (generator d I) (wrap (OneWayKeyGen.paramsWord R p) (I.machine ID.Alg.gen).time B))
      (fun a => OneWayKeyGen.InR R a.1 a.2)=(IDPublicWitness.oneWay R d I y B true).toReal := by
  sorry
