import Definitions.Def_Foundations_IDSampledSecurity

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDSampledSecurity Foundations.SigmaProtocol Foundations.IDNamedFork
open Classical

/-- The closed, internally sampled named-verifier inverter attains the tight repeated-identification security bound. -/
theorem solution (r L : ℕ) (R : Relation) (p : Params) (J : Impl sig) (hs : SpecialSound R p J) (A : Machine 1)
    (views : PMF (R.Y × W)) (fits : ∀ s∈views.support,(encodeTuple [s.2,paramsWord R p,R.encY s.1]).length≤L) :
    let ε := (IDNativeForkGame.game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen≤(invert r L R p J A views true).toReal := by
  exact IDSampledSecurity.security r L R p J hs A views fits
