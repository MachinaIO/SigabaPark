import Definitions.Def_Foundations_GaloisOnlineCanonical

open Foundations
open SigabaNeo Cslib Turing GaloisBlockQueries GaloisAdaptiveDomains GaloisConcreteField GaloisHashedIV
open GaloisRuntimeStream (W)
open GaloisRoundExchange (Params)
open GaloisOnlineRound (word input)
open SealedTagWideSecurity (guarded)
open GaloisSerializedDigest (bytes)
open Foundations.GaloisOnlineCanonical

theorem solution (a : Params) (u : ℕ) (hw : a.t+u=128) (v : NonceBytes) (p : Packet) (c : BitString a.t) (g : Bits → Bits)
    (hv : v.val.length≤a.B) (ha : p.val.ad.length≤a.B) (hc : p.val.ct.length≤a.B) :
    GaloisOnlinePorts.oracle a (guarded g) ((guarded g GaloisReservedFetch.zero).take 128) (1,encodeTuple [bytes v.val,bytes p.val.ad,bytes p.val.ct,PRF.funWord c]) ()=
      PMF.pure ([decide (PRF.funWord (GaloisUsedVerification.actualTag a.t u hw g v p.val)=PRF.funWord c)],()) := by
  exact GaloisOnlineCanonical.tag a u hw v p c g hv ha hc
