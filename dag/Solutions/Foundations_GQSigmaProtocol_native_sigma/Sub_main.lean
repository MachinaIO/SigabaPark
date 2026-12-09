import Definitions.Def_Foundations_GQSigmaStat

open SigabaNeo Foundations Foundations.SigmaProtocol Foundations.GQSigmaProtocol

/-- Native RSA special statistical honest-verifier zero knowledge from finite-bit sampling. -/
theorem solution (p : Params) (k l r e : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r)) (he : e<2^(k+1))
    (hz : 0<p.chalLen) (hh : p.chalLen≤k+1) (cap : 2^p.chalLen≤e) (hp : e.Prime) :
    let J := impl p k (l*r) e (p.secBits+1) hw
    Correct (R k (l*r) e hw) p J ∧ SpecialSound (R k (l*r) e hw) p J ∧ SpecialSHVZK (R k (l*r) e hw) p J := by
  exact package p k l r e hl hr apart hw tight he hz hh cap hp
