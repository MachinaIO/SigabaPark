import Definitions.Def_Foundations_FSBatchTraceExecution

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol DLog FSMixedDecrypt FSBatchHashTrace FSCCAReplayRecords FSElGamalResponse
open scoped ENNReal
open Foundations.FSBatchTraceExecution

theorem solution  (P : ZpParams) (h : ROM.Params) (u : Schnorr.Stmt P) (f : CT P → Word → PMF Word) :
    ∀ {m : ℕ} (x : Fin m → Word) (s : ROM.State),
    let ct := fun i => parse P (x i)
    FSMixedDecrypt.run P h u f (List.ofFn x) s=
      (scan h (fun i => (ct i).map (point P ((Schnorr.rel P).encY u))) s).bind (evaluate P ct f) := by
  apply FSBatchTraceExecution.execution <;> assumption
