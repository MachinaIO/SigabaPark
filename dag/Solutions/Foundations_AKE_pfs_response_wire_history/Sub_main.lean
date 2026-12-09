import Definitions.Def_Foundations_AKETwoWireHistory

open Foundations
open SigabaNeo Cslib AKEPartner AKETwoExchange AKETwoSessions AKETwoOrigin AKEWireCheck
open AKETwoWireHistory

theorem solution (rows : List W) (s : Store) (i : ℕ) (st : Instance)
    (f : AKETwoExchange.First) (r : Second) (past : s.log=encodeTuple rows) :
    book (write s i st (firstWire f) (secondWire r) 2).log=book s.log++[Emission.second i f r] := by
  exact AKETwoWireHistory.second_write rows s i st f r past
