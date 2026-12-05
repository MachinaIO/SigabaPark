import Definitions.Def_Foundations_FDHDynamicSlot

open Foundations FDHDynamicSlot
open SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptivePivot FDHTargetEmbedding
open Foundations.FDHDynamicSlot

/-- A single stateful two-port simulation using the runtime public image has precisely the adaptive planted FDH score, including aborted guesses. -/
theorem solution {α : Type} (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (accept : Word → α → Bool) (C : Client α) (j : ℕ) (s : State) :
    (ProbOracleComp.runWith (host h allow f y) C (.waiting j,s)).map (score accept) =
      atSlot h allow f accept (some y) C j s := by
  exact FDHDynamicSlot.replay h allow f y accept C j s
