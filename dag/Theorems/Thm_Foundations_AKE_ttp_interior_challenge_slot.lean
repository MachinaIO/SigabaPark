import Definitions.Def_Foundations_AKEOnlineChallengeSlot

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineAdaptiveEnrollment AKEOnlineRecipientEnrollment AKEOnlinePortHybrid AKETicketUserHybrid
open AKEOnlineCredentialBirthday hiding store
open AKEOnlineCipherHybrid AKEOnlineBlindDelivery
open AKEOnlineChallengeSlot

theorem Foundations.AKE.ttp_interior_challenge_slot (g : Scheme) (T n stage j : ℕ) (jT : j<T) (pf : Partner) (ideal : Bool) (k : W)
    (q : Fin 7 × W) (s : Base × Option W) (old : Valid T j k s) (r : W × (Base × Option W))
    (hr : r∈(host g T n stage j pf ideal false q s).support) : Valid T j k r.2 := by
  exact AKEOnlineChallengeSlot.preserve g T n stage j jT pf ideal k q s old r hr
