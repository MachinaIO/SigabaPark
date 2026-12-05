import Definitions.Def_Foundations_AKEMessageDomains

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog AKEPartner AKEOneFlows AKEOnlineTickets
open AKEMessageDomains

theorem solution (a : Signature.Params) (ek vk : W) :
    ¬Signature.IsMsg a (payload ⟨longId a.msgLens,ek,vk⟩) := by
  exact AKEMessageDomains.certificate a ek vk
