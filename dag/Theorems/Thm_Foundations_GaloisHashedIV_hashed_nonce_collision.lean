import Definitions.Def_Foundations_GaloisHashedIV

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField GaloisConcreteEncoding GaloisBlockQueries GaloisSerializedDigest
open Foundations.GaloisHashedIV

theorem Foundations.GaloisHashedIV.hashed_nonce_collision (x y : NonceBytes) (hx : x.val.length≠12) (hy : y.val.length≠12) (hxy : x≠y) :
    prob (uniformOfFintype R) (fun k => initial k x=initial k y) ≤
      ((max ((x.val.length+15)/16) ((y.val.length+15)/16)+1 : ℕ) : ℝ)/2^128 := by
  sorry
