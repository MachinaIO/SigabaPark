import Definitions.Def_Foundations_BLSExchangeRecipients

open Foundations Foundations.BLSExchangeRecipients
open Pairing BLSExchange BLSExchangeResolution BLSAggregateWire
variable (P : Certified.Params) {Addr : Type}

theorem solution (alice bob carol : Addr) (ne : carol≠bob) (a c h : BLSExchange.F P) :
    unbound P alice carol a c h (group P (h*a)) (group P (h*c)) =
      some ((alice,group P (h*c)),(carol,group P (h*a))) ∧
    ∀ sa sb,unbound P alice carol a c h (group P (h*a)) (group P (h*c)) ≠ some ((alice,sb),(bob,sa)) := by
  apply BLSExchangeRecipients.substituted <;> assumption
