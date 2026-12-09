import Definitions.Def_Foundations_OPRFOneMoreTapeView

open Foundations Foundations.OPRFOneMoreTapeView
open SigabaNeo Cslib Turing MultiTapeMachine OPRFOneMoreClient ROM
variable {G Y : Type} [DecidableEq G]

theorem solution (C : Codec G Y) (A : Machine 3) (U : PMF G) (V : PMF Y)
    (power : G → G) (input : Word) :
    let P := replay C A A.time (A.machine.initialConfig input)
    (target U V power (compile P {}) {}).map (targetWin power) =
      (A.runWith (host C U V power) input ({},0)).map (fun r => sourceWin power r.2) ∧
    ∀ r ∈ (target U V power (compile P {}) {}).support,
      (∀ z ∈ r.1, z.1 < r.2.challenges.length) ∧ r.2.challenges.length+r.2.solves ≤ A.time := by
  exact Foundations.OPRFOneMoreTapeView.tape_reduction C A U V power input
