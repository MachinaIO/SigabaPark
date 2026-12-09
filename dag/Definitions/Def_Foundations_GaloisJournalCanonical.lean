import Definitions.Def_Foundations_GaloisJournalDriver

/-! Journal entries separate reused encryption nonces from full authenticated ciphertext replays. -/
namespace Foundations.GaloisJournalCanonical
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM GaloisBlockQueries GaloisAdaptiveDomains GaloisConcreteField
open GaloisRuntimeStream (W)
open GaloisSerializedDigest (bytes)
open GaloisJournalJob (nonce entry needle delta)
open GaloisJournalPort (result)
theorem separated (iv iv' ad ct tag : W) : nonce iv≠entry iv' ad ct tag := by
  intro h
  have eq := encodeTuple_injective h
  simp at eq

theorem encryption (iv ad pt ct tag : W) (xs : List W) :
    result false (encodeTuple [iv,ad,pt]) (encodeTuple [tag,ct]) xs=
      (if nonce iv∈xs then ([],xs) else (encodeTuple [tag,ct],nonce iv::entry iv ad ct tag::xs)) := by
  simp [result,needle,delta,GaloisRoundPacket.field,GaloisRoundPacket.rest,GaloisRoundPacket.ad,
    encodeTuple_cons,encodeTuple_nil]

theorem candidate (iv ad ct tag : W) (b : Bool) (xs : List W) :
    result true (encodeTuple [iv,ad,ct,tag]) [b] xs=
      (if entry iv ad ct tag∈xs then ([],xs) else ([b],xs)) := by
  simp [result,needle,delta,GaloisRoundPacket.field,GaloisRoundPacket.rest,GaloisRoundPacket.ad,GaloisRoundPacket.msg,
    GaloisVerifyPacket.claim,encodeTuple_cons,encodeTuple_nil]
end Foundations.GaloisJournalCanonical
