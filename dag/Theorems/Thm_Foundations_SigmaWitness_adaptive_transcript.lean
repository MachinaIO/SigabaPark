import Definitions.Def_Foundations_Sigma

open Foundations SigabaNeo

theorem Foundations.SigmaWitness.adaptive_transcript
    (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (impl : Impl SigmaProtocol.sig)
    (hs : SigmaProtocol.SpecialHVZK R p impl) (y : R.Y) (x x' : R.X)
    (hx : R.rel x y) (hx' : R.rel x' y)
    (challenge : List Bool → List Bool) (hlen : ∀ t, SigmaProtocol.IsChal p (challenge t)) :
    ((SigmaProtocol.commit p impl x y).bind fun ts =>
      (SigmaProtocol.respond p impl x y ts.2 (challenge ts.1)).map fun z => (ts.1, z)) =
    ((SigmaProtocol.commit p impl x' y).bind fun ts =>
      (SigmaProtocol.respond p impl x' y ts.2 (challenge ts.1)).map fun z => (ts.1, z)) := by
  sorry
