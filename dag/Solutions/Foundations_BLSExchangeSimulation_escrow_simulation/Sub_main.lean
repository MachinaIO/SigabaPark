import Definitions.Def_Foundations_BLSExchangeSimulation

open Foundations Foundations.BLSExchangeSimulation
open Pairing BLSExchange BLSAggregateWire Cslib
variable (P : Certified.Params)

theorem solution (a b d k : K P) :
    simulate P (group P a) (group P b) d k = PMF.pure (offer P (a+d) b a (k-b)) := by
  apply BLSExchangeSimulation.identical <;> assumption
