import Definitions.Def_Foundations_GaloisOnlineCanonical

open Foundations
open SigabaNeo Cslib Turing GaloisBlockQueries GaloisAdaptiveDomains GaloisConcreteField GaloisHashedIV
open GaloisRuntimeStream (W)
open GaloisRoundExchange (Params)
open GaloisOnlineRound (word input)
open SealedTagWideSecurity (guarded)
open GaloisSerializedDigest (bytes)
open Foundations.GaloisOnlineCanonical

theorem solution (a : Params) (u : ℕ) (hw : a.t+u=128) (v : NonceBytes) (p : Packet) (g : Bits → Bits)
    (hv : v.val.length≤a.B) (ha : p.val.ad.length≤a.B) (hc : p.val.ct.length≤a.B) (fits : (p.val.ct.length+15)/16≤a.L) :
    GaloisOnlinePorts.oracle a (guarded g) ((guarded g GaloisReservedFetch.zero).take 128) (0,input v p) ()=
      PMF.pure (GaloisRoundReply.encode (eval g (GaloisVariableRound.operation a.t u hw v p)),()) := by
  exact GaloisOnlineCanonical.encryption a u hw v p g hv ha hc fits
