import Definitions.Def_Foundations_AKEOnlinePublicIssuer

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlinePublicIssuer

theorem solution (rows : List W) (p q rP rQ : W) (tq tp : Ticket) :
    let l := view (encodeTuple rows)
    let after := view (encodeTuple (rows++[encodeTuple [unary 3,request p q rP rQ,pairWord tq tp q rQ]]))
    after.entries.lookup (lookupKey q p rP rQ tq)=some l.count ∧
    after.entries.lookup (lookupKey p q rP rQ tp)=some l.count := by
  exact AKEOnlinePublicIssuer.recipients rows p q rP rQ tq tp
