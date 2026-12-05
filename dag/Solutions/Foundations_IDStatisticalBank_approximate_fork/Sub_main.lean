import Definitions.Def_Foundations_IDStatisticalBank

open Foundations
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNamedBankGame
open scoped ENNReal
open Foundations.IDStatisticalBank

/-- The one-sided statistical loss is measured before the fork. The challenge bank, private coins and honest key distribution remain common to both games. -/
theorem solution (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (δ : ℝ≥0∞) (finite : δ≠⊤)
    (close : ∀ k∈(ID.gen d I).support,IDTranscriptError.Close (IDTranscript.transcript d I k.1 k.2) (M.run (IDRelayGame.input d k.1)) δ)
    (width : ∀ k∈(ID.gen d I).support,∀ w∈(M.run (IDRelayGame.input d k.1)).support,w.length≤IDHonestReply.limit I) :
    let ε := (IDStatisticalOutcome.real r d I A true).toReal
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ ε≤t+A.time*δ.toReal ∧
      t^2/r-t/2^p.chalLen≤IDStatisticalOutcome.outcome r R p J d I A M y := by
  exact security r R p J ss d I A M y keep keys laws δ finite close width
