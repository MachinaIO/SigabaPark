import Definitions.Def_Foundations_GaloisVariableRound

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisPolynomial GaloisConcreteField GaloisHashedIV GaloisPrefixBound GaloisBlockQueries GaloisLengths GaloisAdaptiveDomains GaloisFreshStream
open Foundations.GaloisVariableRound

theorem solution (t u : ℕ) (hw : t+u=128) (h : R) (x : Bits) (p : Packet) :
    (uniformOfFintype (Bits → R)).map (GaloisVariableRound.answer t u hw h x p) =
      (uniformAnswer p).map (fun z => (z.1,tagPrefix t u hw z.2)) := by
  exact GaloisVariableRound.fresh t u hw h x p
