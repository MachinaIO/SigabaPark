import Definitions.Def_Foundations_BLSExchange

open Foundations Foundations.BLSExchange
open SigabaNeo Cslib Pairing BLSGroupROM BLSArithmetic BLSAggregateWire
variable (P : Certified.Params)

theorem Foundations.BLSExchange.accepted_escrow_recovers (t h a : BLSExchange.F P) (v w : W) (accepted : test P t h a v w) :
    decrypt P t v w=PMF.pure (group P (h*a)) := by
  sorry
