import Definitions.Def_Foundations_AKETwoOrigin

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKETwoExchange AKETwoSessions AKETwoChecks
open AKETwoOrigin

theorem solution (log : List Emission) (f : AKETwoExchange.First) (r : Second)
    (used : signed f.pk r.cipher f.owner.id∈claims log r.owner.id r.owner.vk) :
    ∃ i a b,Emission.second i a b∈log ∧ a.pk=f.pk ∧ b.cipher=r.cipher ∧ a.owner.id=f.owner.id ∧
      b.owner.id=r.owner.id ∧ b.owner.vk=r.owner.vk := by
  exact AKETwoOrigin.second_origin log f r used
