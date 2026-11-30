import Definitions.Def_Foundations_SigmaReplayCutoff

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
open Foundations.SigmaReplayQueue Foundations.SigmaReplayLoop Foundations.SigmaReplayCutoff Foundations.SigmaShares
open scoped ENNReal

/-- A one-unit expected potential decrease per live round bounds timeout of the actual shared-clock machine. -/
theorem solution (B j a K : ℕ) (R : Machine) (positive : 0<B) (trial : Wd → PMF (Bool × Wd))
    (run : ∀ w,R.run w=(trial w).map (fun p => p.1::p.2))
    (width : ∀ w,∀ p∈(trial w).support,p.2.length=a) (s : State) (hs : Fits B j a s)
    (V : State → ℝ≥0∞) (drift : ∀ t,Fits B j a t → busy t+mean (step j a trial t) V ≤ V t) :
    K*mean ((machine B j a K R).run (framed s)) (fun w => busy (decode (encodeTuple [w]))) ≤ V s := by
  exact Foundations.SigmaReplayCutoff.machine_cutoff B j a K R positive trial run width s hs V drift
