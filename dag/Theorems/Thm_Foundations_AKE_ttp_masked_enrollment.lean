import Definitions.Def_Foundations_AKEOnlineBlindEnrollment

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEOnlineBlindDelivery
open AKEOnlineBlindIssuer AKEOnlineRecipientEnrollment AKETicketUserHybrid
open AKEOnlineBlindEnrollment

theorem Foundations.AKE.ttp_masked_enrollment (g : Scheme) (T j : ℕ) (hj : j≤T) (s : Store) (c : Bool) (id : W) :
    (enroll g c id s).map (snapshotOut T j) = enrollPublic g T j (snapshot T j s) c id := by
  exact AKEOnlineBlindEnrollment.law g T j hj s c id
