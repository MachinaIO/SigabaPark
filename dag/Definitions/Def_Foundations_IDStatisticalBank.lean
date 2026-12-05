import Definitions.Def_Foundations_IDStatisticalOutcome
/-! # Repeated identification with a bounded-error public conversation sampler
The one-sided statistical loss is measured before the fork. The challenge
bank, private coins and honest key distribution remain common to both games. -/
namespace Foundations.IDStatisticalBank
open SigabaNeo Cslib Probability SigmaProtocol IDNamedFork IDNamedBankGame
open scoped ENNReal
attribute [local irreducible] IDPublicNomination.machine IDNamedClient.machine IDPublicWitness.build IDRepeatedHost.real
attribute [local irreducible] IDNamedBankGame.branch IDRepeatedHost.host IDGeneratedSessions.config IDTranscriptError.Close IDTranscript.transcript
set_option maxRecDepth 8192
private theorem number (D W : PMF Bool) (r h n : ℕ) (δ : ℝ≥0∞) (finite : δ≠⊤) (gain : ℝ)
    (close : W true≤D true+n*δ)
    (win : IDStatisticalOutcome.loss D r h≤gain) :
    ∃ t : ℝ,0≤t ∧ t≤1 ∧ (W true).toReal≤t+n*δ.toReal ∧ t^2/r-t/2^h≤gain := by
  have fd := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one D true)
  have ft : (n:ℝ≥0∞)*δ≠⊤ := ENNReal.mul_ne_top (by simp) finite
  have c := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fd,ft⟩) close
  exact ⟨(D true).toReal,ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one D true),
    by simpa only [ENNReal.toReal_add fd ft,ENNReal.toReal_mul,ENNReal.toReal_natCast] using c,win⟩
theorem security (r : ℕ) (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) (M : Machine) (y : W → R.Y) (keep : W → W → W)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (δ : ℝ≥0∞) (finite : δ≠⊤)
    (close : ∀ k∈(ID.gen d I).support,IDTranscriptError.Close (IDTranscript.transcript d I k.1 k.2) (M.run (IDRelayGame.input d k.1)) δ)
    (width : ∀ k∈(ID.gen d I).support,∀ w∈(M.run (IDRelayGame.input d k.1)).support,w.length≤IDHonestReply.limit I) :
    let ε := (IDStatisticalOutcome.real r d I A true).toReal
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ ε≤t+A.time*δ.toReal ∧
      t^2/r-t/2^p.chalLen≤IDStatisticalOutcome.outcome r R p J d I A M y := by
  exact number (IDStatisticalOutcome.test r R p J d I A M y) (IDStatisticalOutcome.real r d I A)
    r p.chalLen A.time δ finite (IDStatisticalOutcome.outcome r R p J d I A M y)
    (IDStatisticalOutcome.sampled r R p J d I A M y keep δ laws close width)
    (IDStatisticalOutcome.fork r R p J ss d I A M y keys)
end Foundations.IDStatisticalBank
