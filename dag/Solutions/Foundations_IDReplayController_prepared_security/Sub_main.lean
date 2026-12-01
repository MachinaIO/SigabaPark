import Definitions.Def_Foundations_IDReplayController

open SigabaNeo Cslib Foundations Foundations.IDReplayController
open Foundations.IDNamedFork (W seeds extractPass)

/-- Deterministic replay with a prepared private coin tape and the named-verifier fork bound. -/
theorem solution {r : ℕ} (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (hs : SigmaProtocol.SpecialSound R p J) (A : Machine 1) (views : PMF (R.Y × W)) :
    let ε := (IDNativeForkGame.game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen ≤ ((Probability.Forking.fork (seeds A views) (pass (r:=r) R p J A)).bind (extractPass R p J) true).toReal := by
  exact IDReplayController.security R p J hs A views
