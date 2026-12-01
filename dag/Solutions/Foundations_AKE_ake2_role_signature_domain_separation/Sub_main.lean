import Definitions.Def_Foundations_AKETwoChecks

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKETwoExchange AKETwoSessions
open AKETwoChecks

theorem solution (x y c id : W) : initial x≠signed y c id := by
  exact AKETwoChecks.domains_disjoint x y c id
