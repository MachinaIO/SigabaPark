import Definitions.Def_Foundations_FSGuestInput

open Foundations
open Cslib SigabaNeo Turing MultiTapeMachine MultiTapePTM StopSim
open Foundations.FSGuestInput

theorem solution {ops : ℕ} {σ : Type} (x actual : Word) (A : Machine ops) (O : Fin ops × Word → StateT σ PMF Word) (s : σ) :
    (machine x A).runWith O actual s=A.runWith O x s := by
  apply FSGuestInput.law <;> assumption
