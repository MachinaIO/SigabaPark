import Definitions.Def_Foundations_SigmaNativeFinalResume
import Definitions.Def_Foundations_SigmaOrClosedProbe
import Definitions.Def_Foundations_OkamotoSampledFork

/-! Inversion with the continuation of a specific native five-channel
impersonator. The seed decoder supplies its input, saved configuration and
remaining private coins. Commitments and responses are read from that same
source table on both forks. -/
namespace Foundations.SigmaResumeInversion
open SigabaNeo Cslib Probability SigmaProtocol SigmaAndABI SigmaOrClosedABI SigmaNativeFinalResume
open OkamotoActive OkamotoAdaptiveFork DLog
theorem okamoto (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) {C : Type}
    [Fintype C] [Nonempty C] [DecidableEq C] (ι : C ↪ K P) (M : Machine 5)
    (resume : List Bool → K P × K P → Saved M) (codec : Codec C (K P) (K P × K P))
    (verify : K P × K P → IDNamedFork.W → C → IDNamedFork.W → Bool)
    (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (B : Machine 2) (t k : ℕ)
    (laws : ∀ h,Okamoto.ProtocolLaws P v h p t (J h)) :
    let A := adapter M resume codec verify
    let ε := (attempt P ι A (OkamotoProbeGame.probe P v p J B) true).toReal
    let δ := loss t B.time P.q
    (ε^2-ε/Fintype.card C-2*δ)*(1-1/(P.q:ℝ))≤(OkamotoSampledFork.game P v ι A p J B k true).toReal+δ+loss k 1 P.q := by
  exact OkamotoSampledFork.security P v ι _ p J B t k laws
theorem disjunction {R : Relation} {p : SigmaProtocol.Params} {A : Interface} {C T Z : Type}
    [AddCommGroup C] [Fintype C] [DecidableEq C] (P : SigmaCompose.Protocol C R.X R.Y T Z) (sound : P.Sound)
    (rel : ∀ x y,P.rel x y ↔ R.rel x y) (a : SigmaAndClosed.Branch R p A) (hs : SpecialHVZK R p A.impl)
    (B : Machine 2) (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2)
    (M : Machine 5) (resume : List Bool → R.Y × R.Y → Saved M) (codec : Codec C (T × T) (C × Z × Z))
    (verify : R.Y × R.Y → IDNamedFork.W → C → IDNamedFork.W → Bool) :
    let att := adapter M resume codec verify
    let probe := fun x y => wiOutput (SigmaOrClosedABI.relation R R) p (SigmaOrClosedProbe.J R p A) B x y
    let D := (Probability.PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys probe)
    let ε := (Forking.accept D (SigmaImpersonation.run (SigmaCompose.orP P P) att) true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P att keys probe true).toReal := by
  exact SigmaOrClosedProbe.inversion P sound rel a hs B keys valid _
end Foundations.SigmaResumeInversion
