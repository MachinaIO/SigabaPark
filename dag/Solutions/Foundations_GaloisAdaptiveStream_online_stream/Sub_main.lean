import Definitions.Def_Foundations_GaloisAdaptiveStream

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisBlockQueries GaloisVariableCounter GaloisHashedIV GaloisSerializedDigest GaloisConcreteField
open GaloisRuntimeStream (W prepare addresses)
open Foundations.GaloisAdaptiveStream

theorem solution (B L : ℕ) (A : Machine 1) (g : W → W) (x : W) :
    (machine B L A).runWith (ParallelRuntimeVector.host g) x ()=A.runWith (host B L g) x () := by
  exact GaloisAdaptiveStream.adaptive B L A g x
