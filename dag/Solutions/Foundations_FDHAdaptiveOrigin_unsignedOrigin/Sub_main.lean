import Definitions.Def_Foundations_FDHAdaptiveOrigin

open Foundations FDHAdaptiveOrigin
open SigabaNeo Cslib ROM FDHROM FDHAdaptiveSlot FDHAdaptiveCacheView FDHAdaptiveGuess FDHAdaptiveSlotTrace

/-- Every newly present FDH preimage in a supported adaptive ROM transcript comes from a recorded fresh public request or a signature query on that message. -/
theorem solution {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (m : Word) (C : Client α) (s : State) (r : Row α) (hr : r∈(trace h allowed f C s).support) :
    (m∈s.schemeLog → m∈r.2.2.schemeLog) ∧
    (s.table.lookup m=none → r.2.2.table.lookup m≠none →
      some m∈r.1 ∨ m∈r.2.2.schemeLog) := by
  exact FDHAdaptiveOrigin.located h allowed f m C s r hr
