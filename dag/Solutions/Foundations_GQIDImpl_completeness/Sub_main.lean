import Definitions.Def_Foundations_GQIDHonest

open SigabaNeo Cslib Foundations
open Foundations.GQIDImpl

/-- Every honestly generated key and every supported honest interaction ends in acceptance when the binary challenge space fits inside the public exponent. -/
theorem solution (p : ID.Params) (k h n e s : ℕ) [NeZero n] (hn : 1<n)
    (hw : n<2^(k+1)) (he : e<2^(k+1)) (hc : 2^h≤e) (hh : h≤k+1) :
    ID.Correct p (impl p k h n e s) := by
  exact Foundations.GQIDImpl.correct p k h n e s hn hw he hc hh
