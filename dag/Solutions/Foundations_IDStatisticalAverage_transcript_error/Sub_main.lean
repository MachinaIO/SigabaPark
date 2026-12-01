import Definitions.Def_Foundations_IDStatisticalAverage

open Foundations
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNamedBankGame
open scoped ENNReal
open Foundations.IDStatisticalAverage

/-- The one-sided statistical loss is measured before the fork. The challenge bank, private coins and honest key distribution remain common to both games. -/
theorem solution (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W) (δ : ℝ≥0∞)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (close : ∀ k∈(ID.gen d I).support, IDTranscriptError.Close (IDTranscript.transcript d I k.1 k.2)
      (M.run (IDRelayGame.input d k.1)) δ)
    (width : ∀ k∈(ID.gen d I).support,∀ w∈(M.run (IDRelayGame.input d k.1)).support,w.length≤IDHonestReply.limit I) :
    ((IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true)≤
      IDNativeForkGame.game r R p J (IDPublicNomination.machine (IDGeneratedSessions.config d I r p.chalLen A) A M) (views R d I y) true+A.time*δ := by
  exact compare r R p J d I A M y keep δ laws close width
