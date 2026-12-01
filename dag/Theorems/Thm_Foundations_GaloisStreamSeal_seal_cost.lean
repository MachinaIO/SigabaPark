import Definitions.Def_Foundations_GaloisStreamSeal

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisConcreteEncoding GaloisConcreteField GaloisBlockQueries GaloisSerializedDigest GaloisPolynomial GaloisLengths
open GaloisRuntimeStream (W)
open Foundations.GaloisStreamSeal

theorem Foundations.GaloisStreamSeal.seal_cost : ∃ K : ℕ,K=500000*KM*1024^2*tagK ∧ ∀ B L t,
    (machine B L t).cost≤K*(space B L+1)^2*Carry.onFirstFactor (32*(space B L+1))*(B+1)^6*(t+1)^2 := by
  sorry
