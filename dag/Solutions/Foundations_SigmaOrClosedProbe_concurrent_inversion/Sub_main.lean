import Definitions.Def_Foundations_SigmaOrClosedProbe

open SigabaNeo Cslib Foundations Foundations.SigmaProtocol Foundations.SigmaAndABI Foundations.SigmaAndClosed Foundations.SigmaOrClosedABI Foundations.SigmaOrClosedProbe

theorem solution {R : Relation} {p : Params} {A : Interface} {C T Z : Type} [AddCommGroup C] [Fintype C] [DecidableEq C]
    (P : SigmaCompose.Protocol C R.X R.Y T Z) (sound : P.Sound) (rel : ∀ x y,P.rel x y ↔ R.rel x y)
    (a : Branch R p A) (hs : SpecialHVZK R p A.impl) (B : Machine 2)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2)
    (att : SigmaOrActive.Attack C R.Y T Z (List Bool)) :
    let probe := fun x y => wiOutput (relation R R) p (J R p A) B x y
    let D := (Probability.PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys probe)
    let ε := (Probability.Forking.accept D (SigmaImpersonation.run (SigmaCompose.orP P P) att) true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P att keys probe true).toReal := by
  exact inversion P sound rel a hs B keys valid att
