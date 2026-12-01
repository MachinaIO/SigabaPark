import Definitions.Def_Foundations_OPRFOneMoreTerminalTape

open Foundations Foundations.OPRFOneMoreTerminalTape
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreOutputTape OPRFOneMoreCacheCapacity
variable {G Y : Type} [DecidableEq G]

theorem solution (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G) (A : Machine 3)
    (T : ℕ) (time : A.time≤T) (width : ∀ g,(C.group g).length≤T) (x : Word) :
    ((machine A T).runWith (ports C U V power T) x ({},0)).map
      (fun r => (readOutput C r.1,(view r.2).2)) =
    (target U V power (compile (replay C A A.time (A.machine.initialConfig x)) {}) {}).map
      (fun r => (some r.1,r.2)) := by
  exact Foundations.OPRFOneMoreTerminalTape.exports C U V power A T time width x
