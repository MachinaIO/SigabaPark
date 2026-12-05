import Definitions.Def_Foundations_IDPublicWitness
/-! # One attempt at generated-key witness extraction
Specializing the repeated-session bound to one verifier preserves the complete machine. -/
namespace Foundations.IDGeneratedSingle
open SigabaNeo Cslib SigmaProtocol IDHostCircuit IDPublicWitness
attribute [local irreducible] build IDRepeatedHost.real oneWay
private theorem unit (a b c : ℝ) (h : a^2/((1:ℕ):ℝ)-a/b≤c) : a^2-a/b≤c := by simpa only [Nat.cast_one,div_one] using h
noncomputable def score (D : PMF Bool) (h : ℕ) := (D true).toReal^2-(D true).toReal/2^h
noncomputable def gain (F : PMF Bool) := (F true).toReal
open Classical in
theorem single (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (sim : ∀ k∈(ID.gen d I).support,M.run (IDRelayGame.input d k.1)=IDTranscript.transcript d I k.1 k.2) :
    score ((IDRepeatedHost.real 1 d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)) p.chalLen≤
      gain (oneWay R d I y (build 1 R p J d I A M)) := by
  let ε := ((IDRepeatedHost.real 1 d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true).toReal
  exact unit ε (2^p.chalLen) (oneWay R d I y (build 1 R p J d I A M) true).toReal
    (IDPublicWitness.security 1 R p J ss d I A M y keep keys laws sim)
end Foundations.IDGeneratedSingle
