import Definitions.Def_Foundations_AKEOnlineHybridIssuer

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKETicketJournal AKEJournalHost
open AKEOnlineHybridIssuer

theorem Foundations.AKE.ttp_protected_ciphertext_endpoint (g : Scheme) (s : Store) (p q : W) (u v : Keys) (rP rQ : W)
    (dom : g.keyLen∈g.cipher.msgLens) :
    samples g s true true p q u v rP rQ=
      if p∈s.honest ∧ q∈s.honest then
        ((issue g v (AKETicketCPA.dummy g) p rP rQ).bind fun tq =>
          (issue g u (AKETicketCPA.dummy g) q rP rQ).map fun tp => (tq,tp)).bind
            (fun pair => (uniformWord g.keyLen).map fun k => (k,pair))
      else distribute g p q u v rP rQ := by
  exact AKEOnlineHybridIssuer.endpoint g s p q u v rP rQ dom
