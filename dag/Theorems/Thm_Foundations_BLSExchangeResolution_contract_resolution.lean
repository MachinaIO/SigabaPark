import Definitions.Def_Foundations_BLSExchangeResolution

open Foundations Foundations.BLSExchangeResolution
open Pairing BLSArithmetic BLSExchange BLSAggregateWire
variable (P : Certified.Params) {Addr : Type}

theorem Foundations.BLSExchangeResolution.contract_resolution (c : Contract P Addr) (t : BLSExchange.F P) (v w sb : W)
    (accepted : test P t c.hash c.keyA v w) (bob : verifies P c.keyB c.hash sb) :
    resolve P c t v w sb=PMF.pure (some ((c.alice,group P (c.hash*c.keyB)),(c.bob,group P (c.hash*c.keyA)))) := by
  sorry
