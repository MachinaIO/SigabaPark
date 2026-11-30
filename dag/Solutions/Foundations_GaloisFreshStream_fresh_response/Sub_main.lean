import Definitions.Def_Foundations_GaloisFreshStream

open Foundations
open Cslib SigabaNeo GaloisCounter GaloisLengths GaloisAdaptiveDomains GaloisPolynomial GaloisConcreteEncoding Probability.PMF
open Foundations.GaloisFreshStream

theorem solution (h : R) (p : Packet) : (uniformOfFintype Row).map (answer h p) = uniformAnswer p := by
  exact GaloisFreshStream.fresh h p
