import Definitions.Def_Foundations_BLSExchangeClosed

open Foundations Foundations.BLSExchangeClosed
open SigabaNeo Cslib Pairing BLSExchangeRawCost BLSExchangeRawLaw BLSAggregateWire BLSGroupROM
open Classical in

theorem solution : ∃ C e : ℕ, ∀ (P : Certified.Params) (A : Machine), ∃ M : Machine,
    honest P A true ≤ solved P M true ∧
    M.cost ≤ C*((P.val.curve.width+P.val.q.log2+(CurveScalar.machine P.val.curve P.val.q.log2).bound+
      (ThresholdBLSTwistAdd.machine P).bound+A.cost)+1)^e := by
  apply BLSExchangeClosed.secure <;> assumption
