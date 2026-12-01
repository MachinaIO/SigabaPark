import Definitions.Def_Foundations_GaloisVerifyReply

open Foundations
open ElGamalM
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP CSM TDFExchange
open GaloisRuntimeStream (W)
open GaloisConcreteField GaloisBlockQueries GaloisLengths GaloisHashedIV GaloisSerializedDigest GaloisAdaptiveDomains
open Foundations.GaloisVerifyReply

theorem solution (N B t : ℕ) (reply key ad msg claim : W) (hr : reply.length≤N) (hk : key.length≤N)
    (ha : ad.length≤N) (hm : msg.length≤N) (hc : claim.length≤N) :
    (machine N B t).run (encodeTuple [reply,key,ad,msg,claim])=
      ((GaloisTagDispatch.machine B t).run (encodeTuple [key,ad,msg,reply])).map
        (fun tag => encodeTuple [[decide (tag=claim)],key]) := by
  exact GaloisVerifyReply.law N B t reply key ad msg claim hr hk ha hm hc
