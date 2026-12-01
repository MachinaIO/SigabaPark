import Definitions.Def_Foundations_AKEMessageDomains

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog AKEPartner AKEOneFlows AKEOnlineTickets
open AKEMessageDomains

theorem Foundations.AKE.certificate_domain_limit (a : Signature.Params) (ek vk : W) :
    ¬Signature.IsMsg a (payload ⟨longId a.msgLens,ek,vk⟩) := by
  sorry
