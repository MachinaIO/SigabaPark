import Definitions.Def_Foundations_SigmaActiveTick

open Classical
open Foundations
open SigabaNeo Cslib Turing StopSim
open Foundations.SigmaActiveTick

/-- The same evaluator runs before and after the transition to impersonation. It reads the original transition table, including query continuations. -/
theorem solution {S Y : Type} (A : Machine 5) (x : W) (o : Q → StateT S PMF W) (endAt : S → Y) (s : S) :
    (A.runWith o x s).map (fun v => endAt v.2)=(uniformWord A.time).bind
      fun bits => eval A x o endAt bits (A.machine.initialConfig x) s := by
  exact Foundations.SigmaActiveTick.sampled A x o endAt s
