import Definitions.Def_Foundations_AKETwoWireHistory

open Foundations
open SigabaNeo Cslib AKEPartner AKETwoExchange AKETwoSessions AKETwoOrigin AKEWireCheck
open AKETwoWireHistory

theorem Foundations.AKE.pfs_response_wire_history (rows : List W) (s : Store) (i : ℕ) (st : Instance)
    (f : AKETwoExchange.First) (r : Second) (past : s.log=encodeTuple rows) :
    book (write s i st (firstWire f) (secondWire r) 2).log=book s.log++[Emission.second i f r] := by
  sorry
