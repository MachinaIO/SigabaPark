import Definitions.Def_Foundations_AKETwoChecks

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKETwoExchange AKETwoSessions
open AKETwoChecks

theorem solution (g : Config) (s : Store) (i : ℕ) (st : Instance) (w : W) (out : Event × Store)
    (h : out∈(receive g s i st w).support) (ok : out.1.finished.isSome=true) :
    ∃ e,candidate st w=some e ∧ Valid g s.authority.1 e := by
  exact AKETwoChecks.delivery g s i st w out h ok
