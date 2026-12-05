import Definitions.Def_Foundations_IDNamedFork

open SigabaNeo Foundations Foundations.SigmaProtocol Foundations.IDNamedFork Cslib Cslib.Probability

/-- Native clocked commitment machine in a replay experiment with named response and shared commitment prefix. -/
theorem Foundations.IDNamedFork.named_extraction {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (hs : SpecialSound R p J)
    (A : Machine 1) (views : PMF (R.Y × W)) :
    let run := pass (r:=r) R p J A
    let first := seeds A views
    let ε := (Forking.accept first run true).toReal
    ε^2/r-ε/2^p.chalLen ≤ ((Forking.fork first run).bind (extractPass R p J) true).toReal := by
  sorry
