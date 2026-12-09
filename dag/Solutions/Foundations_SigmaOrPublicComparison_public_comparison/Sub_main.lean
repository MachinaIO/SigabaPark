import Definitions.Def_Foundations_SigmaOrPublicComparison

namespace Foundations.SigmaOrPublicComparison
open SigabaNeo Cslib Probability SigmaProtocol SigmaNativeProbeCapture SigmaNativeFinalResume
open SigmaAndABI SigmaAndClosed SigmaOrClosedABI

theorem _root_.solution {R : Relation} {p : Params} {V : Interface} {C T Z : Type}
    [AddCommGroup C] [Fintype C] [DecidableEq C] (P : SigmaCompose.Protocol C R.X R.Y T Z)
    (sound : P.Sound) (rel : ∀ x y,P.rel x y ↔ R.rel x y) (a : Branch R p V) (hs : SpecialHVZK R p V.impl)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2) (A : Machine 5)
    (input : R.Y × R.Y → List Bool) (codec : Codec C (T × T) (C × Z × Z))
    (check : R.Y × R.Y → List Bool → C → List Bool → Bool) :
    let f := probe (R:=R) p V A input
    let D := (PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys f)
    let ε := (publicRun (SigmaCompose.orP P P) A codec check D true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P (SigmaSingleActive.final A codec check) keys f true).toReal := by
  apply Foundations.SigmaOrPublicComparison.compare <;> assumption

end Foundations.SigmaOrPublicComparison
