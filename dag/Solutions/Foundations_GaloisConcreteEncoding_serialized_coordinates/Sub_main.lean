import Definitions.Def_Foundations_GaloisConcreteEncoding

open Foundations
open Cslib SigabaNeo GaloisPolynomial GaloisConcreteField GaloisLengths GaloisBlockQueries
open Foundations.GaloisConcreteEncoding

theorem solution (v : BitString 128) : decode (List.ofFn v) = bits.symm v := by
  exact GaloisConcreteEncoding.decode_word v
