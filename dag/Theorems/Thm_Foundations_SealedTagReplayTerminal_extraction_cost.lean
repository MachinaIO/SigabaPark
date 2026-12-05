import Definitions.Def_Foundations_SealedTagReplayTerminal

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog ElGamalM GlueP GGMHM EtMR HashSignS SealedTagOneSignature
open SealedTagRecordTape (privateWord)
open SealedTagHistorySearch (packed)
open Foundations.SealedTagReplayTerminal

theorem Foundations.SealedTagReplayTerminal.extraction_cost : ∃ K : ℕ,K=KM ∧ ∀ B j n t,(SealedTagReplayTerminal.machine B j n t).cost≤K*(workload B j n t)^2 := by
  sorry
