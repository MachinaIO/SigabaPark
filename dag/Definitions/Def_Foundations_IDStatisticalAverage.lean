import Definitions.Def_Foundations_IDStatisticalViews
/-! # Generated-key averaging for statistical transcript simulation
The one-sided statistical loss is measured before the fork. The challenge
bank, private coins and honest key distribution remain common to both games. -/
namespace Foundations.IDStatisticalAverage
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNamedBankGame
open scoped ENNReal
attribute [local irreducible] IDPublicNomination.machine IDNamedClient.machine IDPublicWitness.build IDRepeatedHost.real
attribute [local irreducible] IDNamedBankGame.branch IDRepeatedHost.host IDGeneratedSessions.config IDTranscriptError.Close IDTranscript.transcript
set_option maxRecDepth 1200
private theorem aggregate (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params)
    (I : Impl ID.sig) (A : Machine 4) (B : Machine 1) (y : W → R.Y) (δ : ℝ≥0∞)
    (point : ∀ k∈(ID.gen d I).support,
      IDStatisticalViews.played r d I A k.1 k.2 ≤ IDStatisticalViews.judged r R p J d B (y k.1) k.1+δ) :
    ((IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true)≤
      IDNativeForkGame.game r R p J B (views R d I y) true+δ := by
  unfold IDStatisticalViews.played IDStatisticalViews.judged at point
  rw [bindGame,IDRepeatedHost.real,PMF.map_bind]
  exact IDBankSamplingError.mix (ID.gen d I) _ _ δ point
theorem compare (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (d : ID.Params) (I : Impl ID.sig)
    (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W) (δ : ℝ≥0∞)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (close : ∀ k∈(ID.gen d I).support, IDTranscriptError.Close (IDTranscript.transcript d I k.1 k.2)
      (M.run (IDRelayGame.input d k.1)) δ)
    (width : ∀ k∈(ID.gen d I).support,∀ w∈(M.run (IDRelayGame.input d k.1)).support,w.length≤IDHonestReply.limit I) :
    ((IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true)≤
      IDNativeForkGame.game r R p J (IDPublicNomination.machine (IDGeneratedSessions.config d I r p.chalLen A) A M) (views R d I y) true+A.time*δ := by
  exact aggregate r R p J d I A (IDPublicNomination.machine (IDGeneratedSessions.config d I r p.chalLen A) A M) y (A.time*δ)
    (fun k hk => IDStatisticalViews.singleKey r R p J d I A M (y k.1) k.1 k.2 (keep k.1) δ
      (IDGeneratedSessions.fits d I k hk) (laws k hk) (close k hk) (width k hk))
end Foundations.IDStatisticalAverage
