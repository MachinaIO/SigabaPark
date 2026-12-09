import Definitions.Def_Foundations_SigmaOrPublicComparison

/-! Use the active ID experiment's public input and its two real prover
ports, including wrong-width challenge retirement, for both planted sides. -/
namespace Foundations.SigmaOrIDPublicView
open SigabaNeo Cslib Probability SigmaProtocol SigmaNativeProbeCapture SigmaNativeFinalResume
open SigmaAndABI SigmaAndClosed SigmaOrClosedABI SigmaOrPublicComparison
def publicInput (R : Relation) (p : ID.Params) (y : R.Y × R.Y) :=
  encodeTuple [ID.paramsWord p,(relation R R).encY y]
theorem compare {R : Relation} {p : Params} {V : Interface} {C T Z : Type}
    [AddCommGroup C] [Fintype C] [DecidableEq C] (P : SigmaCompose.Protocol C R.X R.Y T Z)
    (sound : P.Sound) (rel : ∀ x y,P.rel x y ↔ R.rel x y) (a : Branch R p V) (hs : SpecialHVZK R p V.impl)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2) (A : Machine 5)
    (codec : Codec C (T × T) (C × Z × Z)) (check : R.Y × R.Y → List Bool → C → List Bool → Bool)
    (ip : ID.Params) (I : Impl ID.sig) (secret : Sum R.X R.X → R.Y × R.Y → List Bool)
    (laws : ∀ w y,(relation R R).rel w y → SigmaActiveRetirement.Laws ip I (secret w y)
      (relation R R) p (SigmaOrClosedProbe.J R p V) w y) :
    let f := fun w y => sampled A (publicInput R ip y) (SigmaActiveRetirement.direct ip I (secret w y))
    let D := (PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys f)
    let ε := (publicRun (SigmaCompose.orP P P) A codec check D true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P (SigmaSingleActive.final A codec check) keys f true).toReal := by
  intro f D ε
  have law := SigmaOrPrivateInversion.inversion P sound rel a hs keys valid A (publicInput R ip)
    codec check ip I secret laws
  have eq : Forking.accept D (SigmaImpersonation.run (SigmaCompose.orP P P) (SigmaSingleActive.final A codec check))=
      publicRun (SigmaCompose.orP P P) A codec check D := by
    apply congrArg (PMF.bind D)
    funext z
    simp only [←PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext h
    exact congrArg PMF.pure (observe _ _ _ _ _ _ _)
  dsimp only [ε]
  rw [←eq]
  exact law
end Foundations.SigmaOrIDPublicView
