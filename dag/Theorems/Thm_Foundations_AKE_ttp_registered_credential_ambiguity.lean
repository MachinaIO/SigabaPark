import Definitions.Def_Foundations_AKEOnlineRosterInvariant

open Foundations
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEExperiment AKEOnlineDriver AKETicketJournal
open AKEOnlineAdaptiveEnrollment AKEOnlineCipherHybrid AKEOnlinePublicJournal AKEOnlineCredentialBirthday
open AKEOnlineRosterInvariant

theorem Foundations.AKE.ttp_registered_credential_ambiguity (g : Scheme) (n stage : ℕ) (pf : Partner) (ideal mac : Bool) (A : Machine 7) (params : W) :
    (A.runWith (original g A.time n stage pf ideal) (encodeTuple [params,[]]) ((({},[]),[]) : Base)).toOuterMeasure
      {z | ¬determines mac z.2.1.1.registry} ≤
      (A.time.choose 2 : ℕ)*((1:ENNReal)/2^(width g (!mac))) := by
  exact AKEOnlineRosterInvariant.ambiguity g n stage pf ideal mac A params
