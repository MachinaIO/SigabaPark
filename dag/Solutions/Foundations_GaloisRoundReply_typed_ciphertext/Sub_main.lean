import Definitions.Def_Foundations_GaloisRoundReply

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP CSM TDFExchange
open GaloisRuntimeStream (W)
open GaloisConcreteField GaloisBlockQueries GaloisLengths GaloisHashedIV GaloisSerializedDigest GaloisAdaptiveDomains
open Foundations.GaloisRoundReply

theorem solution (B L t u : ℕ) (hw : t+u=128) (key : Bits) (v : NonceBytes) (p : Packet) (g : Bits → Bits)
    (ha : p.val.ad.length≤B) (hc : p.val.ct.length≤B) (fits : (p.val.ct.length+15)/16≤L) :
    let h := bits.symm key
    let x := initial h v
    (GaloisStreamSeal.machine B L t).run (encodeTuple [PRF.funWord key,typedBatch g key v L,bytes p.val.ad,bytes p.val.ct])=
      PMF.pure (encode (GaloisVariableRound.answer t u hw h x p (bits.symm ∘ g))) := by
  exact GaloisRoundReply.bytes_law B L t u hw key v p g ha hc fits
