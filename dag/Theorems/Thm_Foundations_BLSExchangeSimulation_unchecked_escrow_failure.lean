import Definitions.Def_Foundations_BLSExchangeSimulation

open Foundations Foundations.BLSExchangeSimulation
open Pairing BLSExchange BLSAggregateWire Cslib
variable (P : Certified.Params)

theorem Foundations.BLSExchangeSimulation.unchecked_escrow_failure (t h a r z : K P) :
    decrypt P t (group P r) (group P (r*t+z))=PMF.pure (group P z) ∧
    (z≠h*a → ¬test P t h a (group P r) (group P (r*t+z))) := by
  sorry
