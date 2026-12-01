import Definitions.Def_Foundations_GaloisRuntimeStream

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisBlockQueries GaloisVariableCounter GaloisHashedIV GaloisSerializedDigest GaloisConcreteField
open Foundations.GaloisRuntimeStream

theorem solution (B L : ℕ) (key : Bits) (v : NonceBytes) (hv : v.val.length≤B) (g : W → W) :
    (machine B L).runWith (ParallelRuntimeVector.host g) (encodeTuple [PRF.funWord key,bytes v.val]) () =
      PMF.pure ((addresses L key v).flatMap (fun a => (g a).take 128),()) := by
  exact GaloisRuntimeStream.stream B L key v hv g
