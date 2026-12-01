import Definitions.Def_Foundations_OPRFOneMorePreload

open Foundations Foundations.OPRFOneMorePreload
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView
open Cslib.Probability.PMF
variable {G Y X α β : Type} [DecidableEq G] [DecidableEq X]

theorem solution (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G)
    (C : Codec G Y) (A : Machine 3) (x : Word) :
    let P := compile (replay C A A.time (A.machine.initialConfig x)) {}
    (target U V power (preload A.time (fun xs => drain fallback P xs)) {}).map (targetWin power) =
      (A.runWith (host C U V power) x ({},0)).map (fun r => sourceWin power r.2) := by
  exact Foundations.OPRFOneMorePreload.score U V power fallback C A x
