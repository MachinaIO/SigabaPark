import Definitions.Def_Foundations_FSSavedRun

open Foundations SigabaNeo Cslib
open Foundations.FSSavedRun Foundations.ROM
open scoped ENNReal

theorem solution {Q σ α : Type} (O : Q → StateT σ PMF ROM.Word) (P : Split.Prog Q Word α) (s : σ) (j : ℕ) :
    (walk O P s).map (observe j) = (pause O P s j).bind (after O) := by
  exact FSSavedRun.factor O P s j
