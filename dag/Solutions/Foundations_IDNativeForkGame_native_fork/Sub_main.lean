import Definitions.Def_Foundations_IDNativeForkGame

open SigabaNeo Foundations Cslib Cslib.Probability Foundations.SigmaProtocol Foundations.IDNamedFork Foundations.IDNativeForkGame

/-- The acceptance advantage of the clocked native verifier game satisfies the tight fork bound. -/
theorem solution {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (hs : SpecialSound R p J)
    (A : Machine 1) (views : PMF (R.Y × W)) :
    let ε := (game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork (seeds A views) (pass (r:=r) R p J A)).bind (extractPass R p J) true).toReal := by
  exact IDNativeForkGame.security R p J hs A views
