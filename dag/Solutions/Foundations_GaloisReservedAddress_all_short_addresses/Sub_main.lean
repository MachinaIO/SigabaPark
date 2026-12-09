import Definitions.Def_Foundations_GaloisReservedAddress

open Foundations
open SigabaNeo Cslib GaloisBlockQueries GaloisConcreteField GaloisPolynomial GaloisCounter
open GaloisHashedIV GaloisPrefixBound GaloisLaneCoupling GaloisVariableCounter
open Foundations.GaloisReservedAddress

theorem solution (v : NonceBytes) (hv : v.val.length=12) (h : R) (i : GaloisVariableRound.Slot) :
    GaloisVariableRound.position (initial h v) i≠zeroBits := by
  exact GaloisReservedAddress.safe v hv h i
