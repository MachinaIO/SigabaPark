import Definitions.Def_Foundations_GaloisIVLookup

open Foundations
open Cslib Turing SigabaNeo Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisHashedIV GaloisBlockQueries GaloisSerializedDigest GaloisConcreteField GaloisPolynomial
open GaloisIVScheduleTape (W dispatch branch)
open Foundations.GaloisIVLookup

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (B j : ℕ) (key : Bits) (v : NonceBytes) (st : σ)
    (hv : v.val.length≤B) (limit : ∀ w s z,z∈(O (0,w) s).support → z.1.length≤128) :
    (machine B j).runWith O (encodeTuple [PRF.funWord key,bytes v.val]) st =
      O (0,PRF.funWord (GaloisVariableCounter.offset (initial (bits.symm key) v) j)) st := by
  exact GaloisIVLookup.law O B j key v st hv limit
