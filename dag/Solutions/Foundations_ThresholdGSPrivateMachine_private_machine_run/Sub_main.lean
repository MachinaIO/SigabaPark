import Definitions.Def_Foundations_ThresholdGSPrivateMachine

open Foundations
open Foundations.ThresholdGSPrivateMachine
open SigabaNeo Cslib Turing CSM MRoutine ThresholdGSPrivatePorts
open Foundations.ThresholdGSPrivateMachine

theorem solution {τ : Type} (I : Machine) (P : Procs) (A : Machine 2) (N L : ℕ) (O : Fin 2 × W → StateT τ PMF W)
    (x : W) (hx : x.length=N) (t : τ) : (machine I P A N L).runWith O x t=
      (I.run x).bind fun s => A.runWith (respond P L O s) s t := by
  apply Foundations.ThresholdGSPrivateMachine.run (I:=I) (P:=P) (A:=A) (N:=N) (L:=L) (O:=O) (x:=x) (hx:=hx) (t:=t) <;> assumption
