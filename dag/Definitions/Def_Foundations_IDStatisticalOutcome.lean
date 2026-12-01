import Definitions.Def_Foundations_IDStatisticalAverage
/-! # Success probabilities of the generated-key fork
Named expectations keep the averaging and squaring operations on the same
generated-key distribution. -/
namespace Foundations.IDStatisticalOutcome
open SigabaNeo Cslib SigmaProtocol IDNamedFork IDNamedBankGame
open scoped ENNReal
noncomputable def real (r : ℕ) (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) : PMF Bool :=
  (IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)
noncomputable def test (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (A : Machine 4) (M : Machine) (y : W → R.Y) : PMF Bool :=
  IDNativeForkGame.game r R p J (IDPublicNomination.machine (IDGeneratedSessions.config d I r p.chalLen A) A M)
    (views R d I y)
noncomputable def outcome (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (A : Machine 4) (M : Machine) (y : W → R.Y) : ℝ :=
  (IDPublicWitness.oneWay R d I y (IDPublicWitness.build r R p J d I A M) true).toReal
noncomputable def loss (D : PMF Bool) (r h : ℕ) : ℝ :=
  (D true).toReal^2/r-(D true).toReal/2^h
theorem fork (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) (M : Machine) (y : W → R.Y)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1) :
    loss (test r R p J d I A M y) r p.chalLen≤outcome r R p J d I A M y := by
  unfold loss test outcome
  exact IDPublicWitness.native r R p J ss d I A M y keys
theorem sampled (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W) (δ : ℝ≥0∞)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (close : ∀ k∈(ID.gen d I).support, IDTranscriptError.Close (IDTranscript.transcript d I k.1 k.2)
      (M.run (IDRelayGame.input d k.1)) δ)
    (width : ∀ k∈(ID.gen d I).support,∀ w∈(M.run (IDRelayGame.input d k.1)).support,w.length≤IDHonestReply.limit I) :
    real r d I A true≤test r R p J d I A M y true+A.time*δ := by
  unfold real test;exact IDStatisticalAverage.compare r R p J d I A M y keep δ laws close width
end Foundations.IDStatisticalOutcome
