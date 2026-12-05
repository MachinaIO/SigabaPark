import Definitions.Def_Foundations_AKEMessageDomains

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog AKEPartner AKEOneFlows AKEOnlineTickets
open AKEMessageDomains

theorem solution (p : MAC.Params) (rP rQ c : W) :
    ¬MAC.IsMsg p (message (longId p.msgLens) rP rQ c) := by
  exact AKEMessageDomains.ticket p rP rQ c
