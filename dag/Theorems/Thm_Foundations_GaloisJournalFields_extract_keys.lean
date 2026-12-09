import Definitions.Def_Foundations_GaloisJournalFields

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM HashSignS MultiTapeTM
open GaloisRuntimeStream (W)
open GaloisRoundPacket (field rest ad msg size)
open GaloisVerifyPacket (claim)
open Foundations.GaloisJournalFields

theorem Foundations.GaloisJournalFields.extract_keys (B : ℕ) (q ans log : W) (hq : q.length≤B) (ha : ans.length≤B) (hl : log.length≤B) :
    (machine B).run (encodeTuple [ans,q,log])=PMF.pure (encodeTuple (values q ans log)) := by
  sorry
