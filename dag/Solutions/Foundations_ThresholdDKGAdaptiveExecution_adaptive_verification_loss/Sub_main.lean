import Definitions.Def_Foundations_ThresholdDKGAdaptiveExecution

open Foundations
open Foundations.ThresholdDKGAdaptiveExecution
open Cslib Probability ThresholdDKGSealedExecution
open scoped ENNReal
variable {N : ℕ} {A S : Type}
open Foundations.ThresholdDKGAdaptiveExecution

theorem solution (t : ℕ) (env : Driver N A S) (check : Fin N → A → Bool) (rel : Fin N → A → Prop)
    (ε : ℝ≥0∞) (soundness : ∀ s : State N A S, (env (publicView t s.1) s.2).toOuterMeasure
      {z | falseSubmission t check rel s.1 z.1}≤ε) (r : ℕ) (s : State N A S) :
    CloseTo (execute t env check r s) (execute t env (sound check rel) r s) (r*ε) := by
  apply Foundations.ThresholdDKGAdaptiveExecution.execution (t:=t) (env:=env) (check:=check) (rel:=rel) (ε:=ε) (soundness:=soundness) (r:=r) (s:=s) <;> assumption
