import Definitions.Def_Foundations_AKEOnlineVerificationSlots

open Foundations
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEExperiment AKETicketMiss
open AKEJournalHost AKEOnlineForgeryMonitor AKEOnlineTicketForgery
open AKEOnlineVerificationSlots

theorem Foundations.AKE.ttp_recipient_verification_loss (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner) (params : W) :
    advantage (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static A params ≤
      verifierLoss g n A C pf false params + AKEOnlinePortHybrid.hops g n A pf false params +
      advantage (AKEOnlineCipherHybrid.machine g A.time n true true) pf (uniformWord g.keyLen) static A params +
      AKEOnlinePortHybrid.hops g n A pf true params + verifierLoss g n A C pf true params := by
  exact AKEOnlineVerificationSlots.protocol g n A C pf params
