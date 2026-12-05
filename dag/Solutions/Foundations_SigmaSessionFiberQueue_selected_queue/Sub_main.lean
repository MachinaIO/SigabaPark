import Definitions.Def_Foundations_SigmaSessionFiberQueue

open Foundations Foundations.SigmaSessionFiberQueue
open SigabaNeo Cslib SigmaSessionInitTape SigmaReplayClosedQueue SigmaSessionCoupling SigmaReplayPrices
open SigmaReplayPaid SigmaReplayCutoff SigmaReplayLoop SigmaReplayQueue SigmaSessionFiber SigmaSchedule
open scoped ENNReal
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]

theorem solution (p : Params) (hp : 0<p.slots) (hk : p.clock≤Fintype.card C)
    (ok : Tape C p.slots → Fin p.slots → Bool) (enc : Tape C p.slots × Fin p.slots ↪ W)
    (wide : ∀ k,(enc k).length=p.base.j)
    (width : ∀ x z,z∈(p.base.R.run x).support → z.length=p.width+1)
    (replay : ∀ h j,ok h j=true → ((kernel p (enc (h,j))).map Prod.fst true).toReal =
      avg (fun a => if a≠h j ∧ ok (Function.update h j a) j then (1:ℝ) else 0)) :
    avg (fun h => (p.clock * mean ((SigmaSessionInitCost.pipeline p).run (inp (rows ok enc h)))
      (fun w => busy (decode (encodeTuple [w])))).toReal) ≤ 2*p.slots := by
  exact Foundations.SigmaSessionFiberQueue.coupling p hp hk ok enc wide width replay
