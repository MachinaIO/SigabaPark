import Definitions.Def_Foundations_GaloisOnlineRound

open Foundations
open SigabaNeo Cslib Turing
open GaloisRoundExchange (Params)
open GaloisRuntimeStream (W)
open GaloisBlockQueries GaloisHashedIV GaloisAdaptiveDomains GaloisSerializedDigest GaloisConcreteField
open Foundations.GaloisOnlineRound

theorem solution (a : Params) (u : ℕ) (hw : a.t+u=128) (v : NonceBytes) (p : Packet) (g : Bits → Bits)
    (hv : v.val.length≤a.B) (ha : p.val.ad.length≤a.B) (hc : p.val.ct.length≤a.B) (fits : (p.val.ct.length+15)/16≤a.L) :
    GaloisOnlineCipher.oracle a (word g) ((word g GaloisReservedFetch.zero).take 128) (0,input v p) ()=
      PMF.pure (GaloisRoundReply.encode (eval g (GaloisVariableRound.operation a.t u hw v p)),()) := by
  exact GaloisOnlineRound.operation a u hw v p g hv ha hc fits
