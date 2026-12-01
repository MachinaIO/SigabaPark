import Definitions.Def_Foundations_GaloisPayloadWire

open Foundations
open SigabaNeo Cslib GaloisCounter GaloisLengths GaloisBlockQueries GaloisConcreteField GaloisConcreteEncoding
open GaloisSerializedDigest GaloisFreshStream GaloisAdaptiveDomains
open Foundations.GaloisPayloadWire

theorem solution (L : ℕ) (p : Packet) (f : ℕ → Bits) (fits : (p.val.ct.length+15)/16≤L) :
    OTP.xorWord (bytes p.val.ct) (stream L f)=bytes (ciphertext p (pads f)).ct := by
  exact GaloisPayloadWire.typed L p f fits
