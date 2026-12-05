import Definitions.Def_Foundations_NoncePadJournalGate

open SigabaNeo Cslib Foundations
open Foundations.NoncePadJournalGate

theorem Foundations.NoncePadJournalGate.native_replay_gate (S C N : ℕ) (w cmd next : W) (xs : List W)
    (hw : w.length≤C) (hc : cmd.length≤C) (hn : next.length≤C) (hl : (encodeTuple xs).length≤C)
    (count : xs.length≤N) (each : ∀ x∈xs,x.length≤C) :
    (packet S C N).run (encodeTuple [input w cmd next,encodeTuple xs])=
      PMF.pure (if w∈xs then encodeTuple [[],encodeTuple xs] else encodeTuple [NMAC.ComparePhase.request cmd S,next++encodeTuple xs]) := by
  sorry
