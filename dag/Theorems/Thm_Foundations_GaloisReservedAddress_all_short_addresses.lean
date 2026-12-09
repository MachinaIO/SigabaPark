import Definitions.Def_Foundations_GaloisReservedAddress

open Foundations
open SigabaNeo Cslib GaloisBlockQueries GaloisConcreteField GaloisPolynomial GaloisCounter
open GaloisHashedIV GaloisPrefixBound GaloisLaneCoupling GaloisVariableCounter
open Foundations.GaloisReservedAddress

theorem Foundations.GaloisReservedAddress.all_short_addresses (v : NonceBytes) (hv : v.val.length=12) (h : R) (i : GaloisVariableRound.Slot) :
    GaloisVariableRound.position (initial h v) i≠zeroBits := by
  sorry
