import Definitions.Def_Foundations_IDNativeInstances

open SigabaNeo Foundations Cslib Cslib.Probability Foundations.SigmaProtocol Foundations.IDNamedFork Foundations.IDNativeForkGame Foundations.GQSigmaProtocol

/-- The actual Schnorr named-verifier game admits the discrete-logarithm fork bound. -/
theorem solution {r : ℕ} (P : DLog.ZpParams) (p : Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (A : Machine 1) (views : PMF ((Schnorr.rel P).Y × W)) :
    let R := Schnorr.rel P
    let J := SchnorrM.SchnorrImpl.impl P p t
    let ε := (game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork (seeds A views) (pass (r:=r) R p J A)).bind (extractPass R p J) true).toReal := by
  exact IDNativeInstances.schnorr P p t hv cap A views
