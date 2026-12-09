import Definitions.Def_Foundations_AKEOnlineBlindDelivery

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKETicketJournal AKETicketMiss AKEOnlinePublicJournal AKEOnlineCipherHybrid
open AKEOnlineBlindDelivery

theorem Foundations.AKE.ttp_masked_delivery (mac : Bool) (erase : Mask) (keep : ∀ id k,credential mac (erase id k)=credential mac k)
    (g : Scheme) (T n : ℕ) (left right : Bool) (w : W) (s : Raw)
    (good : determines mac s.1.registry) (covered : covers s.1.registry s.2)
    (live : ∀ st∈s.1.sessions,registered s.1.registry st.longTerm) :
    (((machine g T n left right).step (3,w) s).map (project mac erase)) =
      publicPort mac n w (store erase s.1,redact mac s.2) := by
  exact AKEOnlineBlindDelivery.delivery mac erase keep g T n left right w s good covered live
