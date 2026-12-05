import Definitions.Def_Foundations_FSRandomDispatch

open Foundations
open Cslib SigabaNeo Turing MultiTapeMachine MultiTapePTM StopSim FSPhaseDispatch
open Foundations.FSRandomDispatch

theorem solution {ops : ℕ} {σ : Type} (k : ℕ) (port : Fin ops) (A : Machine ops) (O : Fin ops × W → StateT σ PMF W) (w : W) (s : σ) :
    (FSRandomDispatch.machine k port A).runWith O w s=(Probability.PMF.uniformOfFintype (I k)).bind fun i =>
      (FSPhaseDispatch.machine i port A).runWith O w s := by
  apply FSRandomDispatch.law <;> assumption
