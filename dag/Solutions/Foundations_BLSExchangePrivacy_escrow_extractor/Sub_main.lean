import Definitions.Def_Foundations_BLSExchangePrivacy

open Foundations Foundations.BLSExchangePrivacy
open Pairing BLSExchange BLSExchangeSimulation BLSAggregateWire QuadraticPairingCipher Cslib
variable (P : Certified.Params)

theorem solution (tw : TwistLaw P) (extract : View → PMF W) (a b : K P) :
    solver P extract (group P a) (BLSExchange.twist P a) (group P b) (group P (a*b)) =
      ((Probability.PMF.uniformOfFintype (K P × K P)).bind (fun tr =>
        extract (honestView P a b tr.1 tr.2))) (group P (a*b)) := by
  apply BLSExchangePrivacy.reduction <;> assumption
