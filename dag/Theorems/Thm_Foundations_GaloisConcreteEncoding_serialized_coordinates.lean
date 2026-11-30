import Definitions.Def_Foundations_GaloisConcreteEncoding

open Foundations
open Cslib SigabaNeo GaloisPolynomial GaloisConcreteField GaloisLengths GaloisBlockQueries
open Foundations.GaloisConcreteEncoding

theorem Foundations.GaloisConcreteEncoding.serialized_coordinates (v : BitString 128) : decode (List.ofFn v) = bits.symm v := by
  sorry
