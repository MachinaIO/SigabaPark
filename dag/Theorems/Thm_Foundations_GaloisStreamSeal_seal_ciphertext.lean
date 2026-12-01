import Definitions.Def_Foundations_GaloisStreamSeal

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisConcreteEncoding GaloisConcreteField GaloisBlockQueries GaloisSerializedDigest GaloisPolynomial GaloisLengths
open GaloisRuntimeStream (W)
open Foundations.GaloisStreamSeal

theorem Foundations.GaloisStreamSeal.seal_ciphertext (B L t u : ℕ) (hw : t+u=128) (key mask : Bits) (x : Input) (msg pad : W)
    (ha : x.ad.length≤B) (hc : x.ct.length≤B) (hp : pad.length≤128*L)
    (cipher : OTP.xorWord msg pad=bytes x.ct) :
    let tag := digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x + bits.symm mask
    (machine B L t).run (encodeTuple [PRF.funWord key,PRF.funWord mask++pad,bytes x.ad,msg])=
      PMF.pure (encodeTuple [PRF.funWord (GaloisPrefixBound.tagPrefix t u hw tag),bytes x.ct]) := by
  sorry
