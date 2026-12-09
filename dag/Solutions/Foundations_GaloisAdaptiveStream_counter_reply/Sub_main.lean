import Definitions.Def_Foundations_GaloisAdaptiveStream

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisBlockQueries GaloisVariableCounter GaloisHashedIV GaloisSerializedDigest GaloisConcreteField
open GaloisRuntimeStream (W prepare addresses)
open Foundations.GaloisAdaptiveStream

theorem solution (B L : ℕ) (key : Bits) (v : NonceBytes) (hv : v.val.length≤B) (g : W → W) :
    host B L g (0,encodeTuple [PRF.funWord key,bytes v.val]) () =
      PMF.pure ((addresses L key v).flatMap (fun a => (g a).take 128),()) := by
  exact GaloisAdaptiveStream.canonical B L key v hv g
