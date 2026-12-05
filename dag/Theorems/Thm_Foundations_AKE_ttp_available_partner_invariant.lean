import Definitions.Def_Foundations_AKEOnlineAvailablePartners

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineClassifier AKEOnlinePartnerKeys
open AKEOnlineAvailablePartners

theorem Foundations.AKE.ttp_available_partner_invariant (v : View) (rs : List Record) (f : Finish) (c : Claim) (val : Option W)
    (good : Good v rs) (unused : ∀ r∈rs,r.inst.sid≠f.sid) (same : agrees c f) :
    let v' := close v f.sid c
    Good v' (⟨f,v'.result,val⟩::rs) := by
  exact AKEOnlineAvailablePartners.update v rs f c val good unused same
