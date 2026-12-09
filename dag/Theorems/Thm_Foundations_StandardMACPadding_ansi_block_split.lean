import Definitions.Def_Foundations_StandardMACPadding

open Foundations
open SigabaNeo Cslib EncodedPRF CBCFreshSchedule PrefixCBCExpansion SigabaNeo.Tape
open Foundations.StandardMACPadding

theorem Foundations.StandardMACPadding.ansi_block_split {n L : ℕ} (hn : 0 < n) : Function.Injective (split (n:=n) (L:=L)) := by
  sorry
