import Definitions.Def_Foundations_FSReplayFailure

open Foundations SigabaNeo Cslib
open Foundations.ROM Foundations.FSMultiReplay Foundations.FSReplayFailure
open scoped ENNReal

theorem solution (ℓ n : ℕ) (resume : Word → PMF (Option Word)) :
    (failure (row ℓ resume) n true).toReal ≤ 1/(2:ℝ)^ℓ+1/(n+1:ℝ) := by
  exact FSReplayFailure.bound ℓ n resume
