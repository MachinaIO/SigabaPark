import Definitions.Def_Foundations_IDNativeInstances

open SigabaNeo Foundations Cslib Cslib.Probability Foundations.SigmaProtocol Foundations.IDNamedFork Foundations.IDNativeForkGame Foundations.GQSigmaProtocol

/-- The single-slot native identification experiment admits the direct extraction bound. -/
theorem solution (R : Relation) (p : Params) (J : Impl sig) (hs : SpecialSound R p J)
    (A : Machine 1) (views : PMF (R.Y × W)) :
    let ε := (game 1 R p J A views true).toReal
    ε^2-ε/2^p.chalLen≤((Forking.fork (seeds A views) (pass (r:=1) R p J A)).bind (extractPass R p J) true).toReal := by
  exact IDNativeInstances.direct R p J hs A views
