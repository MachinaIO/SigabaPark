import Definitions.Def_Foundations_AKETwoOrigin

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKETwoExchange AKETwoSessions AKETwoChecks
open AKETwoOrigin

theorem solution (log : List Emission) (f : AKETwoExchange.First)
    (used : initial f.pk∈claims log f.owner.id f.owner.vk) :
    ∃ i prev,Emission.first i prev∈log ∧ prev.pk=f.pk ∧ prev.owner.id=f.owner.id ∧ prev.owner.vk=f.owner.vk := by
  exact AKETwoOrigin.first_origin log f used
