import Definitions.Def_Foundations_AKEOnlineAdaptiveEnrollment

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineRecipientEnrollment AKEOnlineCipherHybrid AKETicketUserHybrid
open AKEOnlineAdaptiveEnrollment

theorem Foundations.AKE.ttp_recipient_presampling (g : Scheme) (n stage j : ℕ) (pf : Partner) (ideal mac : Bool) (A : Machine 7) (params : W) :
    ((uniformWord (width g mac)).bind fun k =>
      (A.runWith (host g A.time n stage j pf ideal mac) (encodeTuple [params,[]])
        (((({},[]),[]) : Base),some k)).map Prod.fst)=
      experiment (AKETicketUserHybrid.driver g A.time n stage) pf (uniformWord g.keyLen) static ideal A params := by
  exact AKEOnlineAdaptiveEnrollment.game g n stage j pf ideal mac A params
