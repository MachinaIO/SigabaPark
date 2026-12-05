import Definitions.Def_Foundations_GaloisJournalFields

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM HashSignS MultiTapeTM
open GaloisRuntimeStream (W)
open GaloisRoundPacket (field rest ad msg size)
open GaloisVerifyPacket (claim)
open Foundations.GaloisJournalFields

theorem solution (B : ℕ) (q ans log : W) (hq : q.length≤B) (ha : ans.length≤B) (hl : log.length≤B) :
    (machine B).run (encodeTuple [ans,q,log])=PMF.pure (encodeTuple (values q ans log)) := by
  exact GaloisJournalFields.fields B q ans log hq ha hl
