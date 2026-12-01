import Definitions.Def_Foundations_NoncePadTypedGame

open SigabaNeo Cslib Foundations Foundations.NonceWordFilter Foundations.NonceWordGame
open Foundations.NoncePadPairJournal (machine host)
open Foundations.NoncePadTypedGame

theorem solution {Y} (p : NonceMAC.Params) (g : W → W → W) (enc : Y → W) (f : Args p → Y)
    (ev : ∀ q : Args p,g q.1.val q.2.val=enc (f q)) (A : Machine 1) :
    ((machine p A).runWith (host p g) [] []).map (fun z => MAC.Accepts z.1)=
      (evaluate f (adapt enc (A.machine.runOracle A.time (NonceMAC.paramsWord p)) [])).map (score enc f) := by
  exact Foundations.NoncePadTypedGame.view p g enc f ev A
