import Definitions.Def_Foundations_AKEMessageDomains

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog AKEPartner AKEOneFlows AKEOnlineTickets
open AKEMessageDomains

theorem Foundations.AKE.ticket_domain_limit (p : MAC.Params) (rP rQ c : W) :
    ¬MAC.IsMsg p (message (longId p.msgLens) rP rQ c) := by
  sorry
