import Definitions.Def_Foundations_NoncePadJournalJob

open SigabaNeo Cslib Foundations
open Foundations.NoncePadJournalJob

theorem Foundations.NoncePadJournalJob.disjoint_replay_keys (s : NoncePadPairJournal.Log) (m v : W) :
    (nonce v∈journal s ↔ v∈s.map Prod.snd) ∧ (pair m v∈journal s ↔ (m,v)∈s) := by
  sorry
