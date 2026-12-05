import Definitions.Def_Foundations_AKEOnlinePresampledClient

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEOnlineCipherHybrid
open AKEOnlineBlindEnrollment AKEOnlineBlindDelivery AKEOnlineRecipientEnrollment AKEOnlinePortHybrid
open AKEOnlineClientGame AKEOnlinePublicJournal
open AKEOnlineAdaptiveEnrollment hiding selected
open AKEOnlinePresampledClient

theorem Foundations.AKE.ttp_masked_fixed_registration (g : Scheme) (T n j : ℕ) (hj : j≤T) (s : Base) (q : Fin 7 × W)
    (valid : active j q s=true) (k : W) (len : k.length=g.cipher.keyLen) (O : AKETicketCPA.LR)
    (pf : Partner) (ideal : Bool) :
    (AKEOnlineAdaptiveEnrollment.selected g false s q.2 k).map (AKEOnlineClientGame.project T j)=
      deliver (AKEOnlineCPAClient.driver g T n j O) pf (uniformWord g.keyLen) static ideal q (AKEOnlineClientGame.erase T j s) := by
  exact AKEOnlinePresampledClient.allocation g T n j hj s q valid k len O pf ideal
