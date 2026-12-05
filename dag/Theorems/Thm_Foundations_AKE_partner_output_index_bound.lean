import Definitions.Def_Foundations_AKEUniformPartner

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment
open AKEUniformPartner

theorem Foundations.AKE.partner_output_index_bound (p : Partner) (w out : W) (j : ℕ) (ho : out∈(p.machine.run w).support)
    (hc : classification out=connected j) : j<p.machine.time := by
  sorry
