import Definitions.Def_Foundations_AKEPartner

open Foundations
open SigabaNeo Cslib
open AKEPartner

theorem Foundations.AKE.hsm_exposure_accounting (e : Exposure) (log : List Record) (i : Finish) (now : ℕ)
    (hc : i.peer∉e.corrupt) (hp : i.peer∉e.compromised) :
    allowed hsm e log i now=true ↔ i.peer∈e.honest ∧
      (∃ a∈e.accesses, a.1=i.peer ∧ i.started≤a.2 ∧ a.2≤now) ∧
      vulnerableCount log i.peer < accessCount e i.peer := by
  sorry
