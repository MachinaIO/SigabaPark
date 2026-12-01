import Definitions.Def_Foundations_GaloisTagDispatch

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisBlockQueries GaloisSerializedDigest GaloisConcreteField GaloisPolynomial GaloisPrefixBound GaloisLengths GaloisConcreteEncoding
open Foundations.GaloisTagDispatch

theorem Foundations.GaloisTagDispatch.variable_tag_cost : ∃ K : ℕ,K=500000*(KM*300000^2)*((KM+6*3^42*65*241)*16) ∧ ∀ B t,(GaloisTagDispatch.machine B t).cost≤K*(B+1)^6*(t+1)^2 := by
  sorry
