import Definitions.Def_Foundations_StandardMACPadding

open Foundations
open SigabaNeo Cslib EncodedPRF CBCFreshSchedule PrefixCBCExpansion SigabaNeo.Tape
open Foundations.StandardMACPadding

theorem Foundations.StandardMACPadding.classes_injective {n : ℕ} (hn : 0<n) : Function.Injective (classes hn) := by
  sorry
