import Definitions.Def_Foundations_GaloisJournalCanonical

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM GaloisBlockQueries GaloisAdaptiveDomains GaloisConcreteField
open GaloisRuntimeStream (W)
open GaloisSerializedDigest (bytes)
open GaloisJournalJob (nonce entry needle delta)
open GaloisJournalPort (result)
open Foundations.GaloisJournalCanonical

theorem solution (iv ad pt ct tag : W) (xs : List W) :
    result false (encodeTuple [iv,ad,pt]) (encodeTuple [tag,ct]) xs=
      (if nonce iv∈xs then ([],xs) else (encodeTuple [tag,ct],nonce iv::entry iv ad ct tag::xs)) := by
  exact GaloisJournalCanonical.encryption iv ad pt ct tag xs
