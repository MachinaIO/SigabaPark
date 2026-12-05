import Definitions.Def_Foundations_AKETwoWireHistory

open Foundations
open SigabaNeo Cslib AKEPartner AKETwoExchange AKETwoSessions AKETwoOrigin AKEWireCheck
open AKETwoWireHistory

theorem solution (rows : List W) (s : Store) (i : ℕ) (st : Instance) (msg : W) (f : AKETwoExchange.First)
    (past : s.log=encodeTuple rows) :
    book (write s i st msg (firstWire f) 0).log=book s.log++[Emission.first i f] := by
  exact AKETwoWireHistory.first_write rows s i st msg f past
