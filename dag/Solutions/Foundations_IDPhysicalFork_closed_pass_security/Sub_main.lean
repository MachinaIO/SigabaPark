import Definitions.Def_Foundations_IDPhysicalFork

open SigabaNeo Cslib Foundations Foundations.IDNamedFork Foundations.IDPhysicalFork

/-- Tight named-verifier security by running the same closed pass machine twice on spliced banks. -/
theorem solution {r : ℕ} (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (ss : SigmaProtocol.SpecialSound R p J) (A : Machine 1) (N : ℕ) (views : PMF (R.Y × W))
    (len : ∀ s∈(seeds A views).support,(IDPairLoader.outer s.2.2 s.2.1).length≤N) :
    let ε := (IDNativeForkGame.game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen≤((fork r R p J A N views).bind (extractPass R p J) true).toReal := by
  exact IDPhysicalFork.security R p J ss A N views len
