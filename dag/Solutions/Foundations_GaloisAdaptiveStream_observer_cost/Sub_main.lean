import Definitions.Def_Foundations_GaloisAdaptiveStream

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisBlockQueries GaloisVariableCounter GaloisHashedIV GaloisSerializedDigest GaloisConcreteField
open GaloisRuntimeStream (W prepare addresses)
open Foundations.GaloisAdaptiveStream

theorem solution (B L : ℕ) (A : Machine 1) : (machine B L A).cost≤overhead B L A*A.cost := by
  exact GaloisAdaptiveStream.resource B L A
