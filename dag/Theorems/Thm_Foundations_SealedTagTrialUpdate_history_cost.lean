import Definitions.Def_Foundations_SealedTagTrialUpdate

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open SealedTagOneSignature (Row History record wire W)
open SealedTagRecordTape (privateWord)
open SealedTagAppendTape (tally publicLog state)
open SealedTagHistorySearch (packed)
open Foundations.SealedTagTrialUpdate

theorem Foundations.SealedTagTrialUpdate.history_cost (B v n : ℕ) : (machine B v n).cost≤budget B v n := by
  sorry
