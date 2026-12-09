import Definitions.Def_Foundations_GaloisVerifyPacket

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM HashSignS MultiTapeTM
open GaloisRuntimeStream (W)
open GaloisRoundPacket (field rest ad msg size)
open Foundations.GaloisVerifyPacket

theorem Foundations.GaloisVerifyPacket.verification_request (N B L : ℕ) (key q : W) (hk : key.length≤N) (hq : q.length≤N) :
    (machine N B L).run (encodeTuple [key,q])=((GaloisRuntimeStream.prepare B L).run (encodeTuple [key,field q])).map
      (fun batch => encodeTuple [batch,saved key q]) := by
  sorry
