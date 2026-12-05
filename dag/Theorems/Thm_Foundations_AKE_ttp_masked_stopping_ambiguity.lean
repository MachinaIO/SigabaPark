import Definitions.Def_Foundations_AKEOnlineClientGame

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineCipherHybrid AKEOnlinePublicJournal AKEOnlinePortHybrid AKEOnlineCPAClient
open AKEOnlineClientGame

theorem Foundations.AKE.ttp_masked_stopping_ambiguity (g : Scheme) (n stage : ℕ) (pf : Partner) (ideal mac : Bool) (A : Machine 7) (params : W) :
    (A.runWith (AKEOnlineAdaptiveEnrollment.original g A.time n stage pf ideal)
      (encodeTuple [params,[]]) ((({},[]),[]) : Full)).toOuterMeasure {z | ambiguous mac z.2.1} ≤
      (A.time.choose 2 : ℕ)*((1:ENNReal)/2^(AKEOnlineAdaptiveEnrollment.width g (!mac))) := by
  exact AKEOnlineClientGame.stopping g n stage pf ideal mac A params
