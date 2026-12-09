import Definitions.Def_Foundations_OPRFDHClock

open Foundations Foundations.OPRFDHClock
open SigabaNeo Cslib.Probability.PMF OPRFDHSenderView

theorem solution (q : ℕ) [hp : Fact q.Prime] (odd : 2<q) (a k : ZMod q)
    (M : Machine) (input : List Bool) (decode : List Bool → ZMod q) :
    (M.run input).map decode ≠ (run a k (fun v => PMF.pure (v,0))).map Prod.fst := by
  exact Foundations.OPRFDHClock.clock q odd a k M input decode
