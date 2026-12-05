import Definitions.Def_Foundations_AKEMessageDomains

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog AKEPartner AKEOneFlows AKEOnlineTickets
open AKEMessageDomains

theorem Foundations.AKE.encrypted_identity_domain_limit (e : PKE.Params) (k : W) :
    ¬PKE.IsMsg e (encodeTuple [k,longId e.msgLens]) := by
  sorry
