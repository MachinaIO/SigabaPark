import Definitions.Def_Foundations_GaloisShortForgery

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisNonceTranscript GaloisCounter GaloisPolynomial GaloisConcreteField GaloisPrefixBound GaloisNonceIntegrity
open Foundations.GaloisShortForgery

theorem solution (t u : ℕ) (hw : t+u=128) (B Q : ℕ) (ask : Log R → PMF Query)
    (send : Log R → PMF (Attempt t)) :
    prob (game t u hw B Q ask send) (·=true) ≤ ((B+1:ℕ):ℝ)/2^t := by
  exact GaloisShortForgery.integrity t u hw B Q ask send
