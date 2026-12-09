import Definitions.Def_Foundations_GaloisTablePrivacy

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisAdaptiveDomains GaloisCounter GaloisLengths GaloisPolynomial GaloisFreshStream GaloisNonceTranscript GaloisConcreteEncoding
open Foundations.GaloisTablePrivacy

theorem Foundations.GaloisTablePrivacy.adaptive_privacy (b : Bool) (q : ℕ) (ask : Ask) :
    (uniformOfFintype (PRF.Funs 128 128)).bind (play b q ask) = hidden ask q [] := by
  sorry
