import Definitions.Def_Foundations_AKEOnlinePortHybrid

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEJournalHost AKETicketJournal AKEOnlineHybridIssuer AKETicketUserHybrid
open AKEOnlineCipherHybrid AKEWireCheck
open AKEOnlinePortHybrid

theorem Foundations.AKE.ttp_recipient_game_loss (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner) (params : W) :
    advantage (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static A params ≤
      miss g n A C pf false params + hops g n A pf false params +
      advantage (machine g A.time n true true) pf (uniformWord g.keyLen) static A params +
      hops g n A pf true params + miss g n A C pf true params := by
  exact AKEOnlinePortHybrid.game_loss g n A C pf params
