import Definitions.Def_Foundations_AKEOnlineAdaptiveForgery

open Foundations
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEExperiment AKETicketMiss
open AKEJournalHost AKEOnlineForgeryMonitor AKEOnlineTicketForgery AKEOnlineSessionDomain
open AKEOnlineAdaptiveForgery

theorem Foundations.AKE.ttp_adaptive_mac_verification (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner)
    (ideal : Bool) (params : W) :
    prob (AKETicketGuard.monitor g n A C pf ideal false params) (fun r => r.2.2=true) ≤
      prob (AKEOnlineForgeryMonitor.experiment g n A C pf ideal params) (fun r => r.2.accepted=true) := by
  exact AKEOnlineAdaptiveForgery.accepts g n A C pf ideal params
