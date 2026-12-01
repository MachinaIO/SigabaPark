import Definitions.Def_Foundations_GaloisIVScheduleTape

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisBlockQueries GaloisHashedIV GaloisLaneCoupling GaloisSerializedDigest GaloisConcreteField GaloisPolynomial
open Foundations.GaloisIVScheduleTape

theorem solution (B : ℕ) (key : Bits) (v : NonceBytes) (hv : v.val.length≤B) :
    (machine B).run (encodeTuple [PRF.funWord key,bytes v.val])=PMF.pure (PRF.funWord (initial (bits.symm key) v)) := by
  exact GaloisIVScheduleTape.compiled B key v hv
