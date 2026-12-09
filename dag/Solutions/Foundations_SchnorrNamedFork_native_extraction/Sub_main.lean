import Definitions.Def_Foundations_SchnorrNamedFork

open SigabaNeo Foundations Cslib Cslib.Probability Foundations.SigmaProtocol Foundations.IDNamedFork

/-- The named-verifier fork extracts a discrete logarithm using the compiled Schnorr machines. -/
theorem solution {r : ℕ} (P : DLog.ZpParams) (p : Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (A : Machine 1) (views : PMF ((Schnorr.rel P).Y × W)) :
    let R := Schnorr.rel P
    let J := SchnorrM.SchnorrImpl.impl P p t
    let run := pass (r:=r) R p J A
    let first := seeds A views
    let ε := (Forking.accept first run true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork first run).bind (extractPass R p J) true).toReal := by
  exact SchnorrNamedFork.security P p t hv cap A views
