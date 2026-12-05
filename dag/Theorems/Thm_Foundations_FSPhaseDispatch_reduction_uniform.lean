import Definitions.Def_Foundations_FSPhaseDispatch

open Foundations
open Cslib SigabaNeo Turing MultiTapeMachine MultiTapePTM StopSim
open Foundations.FSPhaseDispatch

theorem Foundations.FSPhaseDispatch.reduction_uniform {ops : ℕ} {σ : Type} (j : ℕ) (port : Fin ops) (A : Machine ops) (O : Fin ops × W → StateT σ PMF W) (w : W) (s : σ) :
    (machine j port A).runWith O w s =
      (A.runWith (host j port O) w (⟨j+1,by omega⟩,s)).map (fun v => (v.1,v.2.2)) := by sorry
