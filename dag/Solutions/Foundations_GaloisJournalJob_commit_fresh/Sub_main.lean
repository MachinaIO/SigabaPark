import Definitions.Def_Foundations_GaloisJournalJob

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog CSM TDFExchange
open GaloisRuntimeStream (W)
open GaloisRoundPacket (field ad msg)
open GaloisVerifyPacket (claim)
open Foundations.GaloisJournalJob

theorem solution (B H : ℕ) (verify : Bool) (q ans : W) (xs : List W) (hq : q.length≤B) (ha : ans.length≤B)
    (hl : (encodeTuple xs).length≤B) (count : xs.length≤H) (each : ∀ w∈xs,w.length≤B) :
    (machine B H verify).run (encodeTuple [ans,q,encodeTuple xs])=PMF.pure
      (if needle verify q∈xs then encodeTuple [[],encodeTuple xs] else encodeTuple [ans,encodeTuple (delta verify q ans++xs)]) := by
  exact GaloisJournalJob.commit B H verify q ans xs hq ha hl count each
