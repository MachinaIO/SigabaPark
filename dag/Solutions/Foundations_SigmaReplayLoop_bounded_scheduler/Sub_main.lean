import Definitions.Def_Foundations_SigmaReplayLoop

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
open Foundations.SigmaReplayQueue Foundations.SigmaReplayLoop Foundations.SigmaShares

/-- One global replay clock over the entire queue, with an exact law for state-dependent randomized replay. -/
theorem solution (B j a K : ℕ) (R : Machine) (positive : 0<B) (trial : Wd → PMF (Bool × Wd))
    (run : ∀ w,R.run w=(trial w).map (fun p => p.1::p.2))
    (width : ∀ w,∀ p∈(trial w).support,p.2.length=a) (s : State) (hs : Fits B j a s) :
    (machine B j a K R).run (framed s)=(iterate (step j a trial) K s).map pack := by
  exact Foundations.SigmaReplayLoop.law B j a K R positive trial run width s hs
