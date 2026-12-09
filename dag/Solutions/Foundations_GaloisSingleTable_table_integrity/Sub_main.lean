import Definitions.Def_Foundations_GaloisSingleTable

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisCounter GaloisAdaptiveDomains GaloisPolynomial GaloisConcreteEncoding GaloisConcreteField GaloisNonceTranscript
open Foundations.GaloisSingleTable

theorem solution (B Q : ℕ) (ask : Ask) (submit : Submit) :
    prob ((uniformOfFintype (PRF.Funs 128 128)).bind (fun g => play B Q ask submit (typed g))) (·=true) ≤
      ((B+1 : ℕ) : ℝ)/2^128 := by
  exact GaloisSingleTable.bound B Q ask submit
