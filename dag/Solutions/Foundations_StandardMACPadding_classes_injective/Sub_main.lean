import Definitions.Def_Foundations_StandardMACPadding

open Foundations
open SigabaNeo Cslib EncodedPRF CBCFreshSchedule PrefixCBCExpansion SigabaNeo.Tape
open Foundations.StandardMACPadding

theorem solution {n : ℕ} (hn : 0<n) : Function.Injective (classes hn) := by
  exact Foundations.StandardMACPadding.classes_inj hn
