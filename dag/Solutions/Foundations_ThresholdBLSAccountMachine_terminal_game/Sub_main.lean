import Definitions.Def_Foundations_ThresholdBLSAccountMachine

open Foundations
open Foundations.ThresholdBLSAccountMachine
open SigabaNeo Cslib Turing CSM MRoutine ThresholdBLSAccountPorts

theorem solution {τ : Type} (I E : Machine) (A : Machine 2) (N L : ℕ) (O : Fin 2 × W → StateT τ PMF W)
    (x : W) (hx : x.length=N) (t : τ) :
    let D := driver I E A N
    let B := limit I E D.time L
    (machine I E A N L).runWith O x t=(I.run x).bind fun s =>
      (A.runWith (capped O L) (ThresholdBLSViewPort.result I.time [] s) t).bind fun z =>
        (terminal B L E O z.1 s z.2).map (fun y => (y.1,y.2.2)) := by
  apply Foundations.ThresholdBLSAccountMachine.run <;> assumption
