import Definitions.Def_Foundations_IDNativeInstances

open SigabaNeo Foundations Cslib Cslib.Probability Foundations.SigmaProtocol Foundations.IDNamedFork Foundations.IDNativeForkGame Foundations.GQSigmaProtocol

/-- The actual RSA Sigma named-verifier game admits the root-extraction fork bound. -/
theorem solution {slots : ℕ} (p : Params) (k l r e : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r)) (he : e<2^(k+1))
    (hz : 0<p.chalLen) (hh : p.chalLen≤k+1) (cap : 2^p.chalLen≤e) (hp : e.Prime)
    (A : Machine 1) (views : PMF ((R k (l*r) e hw).Y × W)) :
    let rel := R k (l*r) e hw
    let J := impl p k (l*r) e (p.secBits+1) hw
    let ε := (game slots rel p J A views true).toReal
    ε^2/slots-ε/2^p.chalLen≤((Forking.fork (seeds A views) (pass (r:=slots) rel p J A)).bind (extractPass rel p J) true).toReal := by
  exact IDNativeInstances.rsa p k l r e hl hr apart hw tight he hz hh cap hp A views
