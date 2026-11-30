import Definitions.Def_Foundations_GaloisHashedIV

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField GaloisConcreteEncoding GaloisBlockQueries GaloisSerializedDigest
open Foundations.GaloisHashedIV

theorem Foundations.GaloisHashedIV.initial_counter_tape (key : Bits) (v : NonceBytes) (hv : v.val.length≠12) :
    (GaloisAuthTape.machine 0 v.val.length).run
      (encodeTuple [PRF.funWord key,[],bytes v.val,PRF.funWord (bits 0)]) =
      PMF.pure (PRF.funWord (initial (bits.symm key) v)) := by
  sorry
