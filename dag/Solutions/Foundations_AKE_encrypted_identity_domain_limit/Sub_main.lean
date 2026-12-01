import Definitions.Def_Foundations_AKEMessageDomains

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog AKEPartner AKEOneFlows AKEOnlineTickets
open AKEMessageDomains

theorem solution (e : PKE.Params) (k : W) :
    ¬PKE.IsMsg e (encodeTuple [k,longId e.msgLens]) := by
  exact AKEMessageDomains.encryption e k
