import Definitions.Def_Foundations_SigmaStoredOrSide

namespace Foundations.SigmaStoredOrSide
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaOrClosedABI
open SigmaOrClosedProbe (J)

open Classical in
theorem _root_.solution {R : Relation} {p : Params} {V : Interface} (a : Branch R p V)
    (hv : SpecialHVZK R p V.impl) (sound : SpecialSound R p V.impl) (B : Machine 2) (A : Machine 1) (L : ℕ)
    (keys : PMF (R.X × R.Y)) (legal : ∀ k∈keys.support,R.rel k.1 k.2)
    (fit : ∀ s∈(SigmaOrActive.coins keys (fun x y => wiOutput (relation R R) p (J R p V) B x y) false).support,
      (encodeTuple [s.2,paramsWord (relation R R) p,(relation R R).encY s.1]).length≤L) :
    let views := SigmaOrActive.coins keys (fun x y => wiOutput (relation R R) p (J R p V) B x y)
    let ε := (IDNativeForkGame.game 1 (relation R R) p (J R p V) A (views false) true).toReal
    (ε^2-ε/2^p.chalLen)/2 ≤
      (SigmaSelection.trial (fun b => results R p V A L (views b)) (label R) true true).toReal := by
  apply Foundations.SigmaStoredOrSide.separation <;> first | assumption

end Foundations.SigmaStoredOrSide
