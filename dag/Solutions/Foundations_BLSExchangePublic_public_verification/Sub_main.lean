import Definitions.Def_Foundations_BLSExchangePublic

open Foundations Foundations.BLSExchangePublic
open Pairing PairingFunctionalEvaluation BLSExchangeResolution
variable (P : Certified.Params)

theorem solution (t a h : K P) (v w : BasePoint) (hv : InSource P v) (hw : InSource P w)
    (ok : verifier P (twist P t) (twist P a) (source P h) v w=true) :
    BLSExchange.decrypt P t (P.val.curve.encPoint v) (P.val.curve.encPoint w) =
      PMF.pure (BLSAggregateWire.group P (h*a)) := by
  apply BLSExchangePublic.accepted <;> assumption
