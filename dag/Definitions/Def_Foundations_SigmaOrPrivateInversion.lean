import Definitions.Def_Foundations_SigmaSingleActive
import Definitions.Def_Foundations_SigmaActiveRetirement

namespace Foundations.SigmaOrPrivateInversion
open SigabaNeo Cslib Probability SigmaProtocol SigmaNativeFinalResume SigmaNativeProbeCapture
open SigmaAndABI SigmaAndClosed SigmaOrClosedABI SigmaSingleActive
theorem inversion {R : Relation} {p : Params} {V : Interface} {C T Z : Type}
    [AddCommGroup C] [Fintype C] [DecidableEq C] (P : SigmaCompose.Protocol C R.X R.Y T Z)
    (sound : P.Sound) (rel : ∀ x y,P.rel x y ↔ R.rel x y) (a : Branch R p V) (hs : SpecialHVZK R p V.impl)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2) (A : Machine 5)
    (input : R.Y × R.Y → List Bool) (codec : Codec C (T × T) (C × Z × Z))
    (check : R.Y × R.Y → List Bool → C → List Bool → Bool)
    (ip : ID.Params) (I : Impl ID.sig) (secret : Sum R.X R.X → R.Y × R.Y → List Bool)
    (laws : ∀ w y,(relation R R).rel w y → SigmaActiveRetirement.Laws ip I (secret w y)
      (relation R R) p (SigmaOrClosedProbe.J R p V) w y) :
    let att := final A codec check
    let probe := fun w y => sampled A (input y) (SigmaActiveRetirement.direct ip I (secret w y))
    let D := (PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys probe)
    let ε := (Forking.accept D (SigmaImpersonation.run (SigmaCompose.orP P P) att) true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P att keys probe true).toReal := by
  intro att probe D ε
  apply SigmaOrActive.honest_inversion
  · exact sound
  · intro k hk;exact (rel _ _).mpr (valid k hk)
  · intro l r hl hr
    apply SigmaActiveRetirement.private_view p _ (SigmaOrClosedSecurity.hvzk a a hs hs) ip I
      _ _ (Sum.inl l.1) (Sum.inr r.1) (l.2,r.2)
    · exact laws _ _ ((rel _ _).mp hl)
    · exact laws _ _ ((rel _ _).mp hr)
    · exact (rel _ _).mp hl
    · exact (rel _ _).mp hr
end Foundations.SigmaOrPrivateInversion
