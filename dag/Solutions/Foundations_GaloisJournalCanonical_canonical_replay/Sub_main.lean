import Definitions.Def_Foundations_GaloisJournalCanonical

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM GaloisBlockQueries GaloisAdaptiveDomains GaloisConcreteField
open GaloisRuntimeStream (W)
open GaloisSerializedDigest (bytes)
open GaloisJournalJob (nonce entry needle delta)
open GaloisJournalPort (result)
open Foundations.GaloisJournalCanonical

theorem solution (iv ad ct tag : W) (b : Bool) (xs : List W) :
    result true (encodeTuple [iv,ad,ct,tag]) [b] xs=
      (if entry iv ad ct tag∈xs then ([],xs) else ([b],xs)) := by
  exact GaloisJournalCanonical.candidate iv ad ct tag b xs
