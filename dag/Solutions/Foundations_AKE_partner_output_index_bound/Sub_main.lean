import Definitions.Def_Foundations_AKEUniformPartner

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment
open AKEUniformPartner

theorem solution (p : Partner) (w out : W) (j : ℕ) (ho : out∈(p.machine.run w).support)
    (hc : classification out=connected j) : j<p.machine.time := by
  exact AKEUniformPartner.index_bound p w out j ho hc
