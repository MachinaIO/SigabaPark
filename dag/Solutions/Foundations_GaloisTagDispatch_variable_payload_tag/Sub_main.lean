import Definitions.Def_Foundations_GaloisTagDispatch

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisBlockQueries GaloisSerializedDigest GaloisConcreteField GaloisPolynomial GaloisPrefixBound GaloisLengths GaloisConcreteEncoding
open Foundations.GaloisTagDispatch

theorem solution (B t u : ℕ) (hw : t+u=128) (key mask : Bits) (x : Input) (ha : x.ad.length≤B) (hc : x.ct.length≤B) :
    let tag := digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x + bits.symm mask
    (machine B t).run (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask])=
    PMF.pure (PRF.funWord (tagPrefix t u hw tag)) := by
  exact GaloisTagDispatch.compiled B t u hw key mask x ha hc
