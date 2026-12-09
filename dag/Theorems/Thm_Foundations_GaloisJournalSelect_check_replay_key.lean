import Definitions.Def_Foundations_GaloisJournalSelect

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open NoncePadJournalGate (W input)
open Foundations.GaloisJournalSelect

theorem Foundations.GaloisJournalSelect.check_replay_key (C H : ℕ) (needle ans delta : W) (xs : List W) (hw : needle.length≤C) (ha : ans.length≤C)
    (hd : delta.length≤C) (hl : (encodeTuple xs).length≤C) (count : xs.length≤H) (each : ∀ w∈xs,w.length≤C) :
    (machine C H).run (encodeTuple [input needle ans delta,encodeTuple xs])=
      PMF.pure (if needle∈xs then encodeTuple [[],encodeTuple xs] else encodeTuple [ans,delta++encodeTuple xs]) := by
  sorry
