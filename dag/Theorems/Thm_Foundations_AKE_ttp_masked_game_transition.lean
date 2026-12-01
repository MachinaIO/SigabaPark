import Definitions.Def_Foundations_AKEOnlineClientGame

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineCipherHybrid AKEOnlinePublicJournal AKEOnlinePortHybrid AKEOnlineCPAClient
open AKEOnlineClientGame

theorem Foundations.AKE.ttp_masked_game_transition (g : Scheme) (T n j : ℕ) (hj : j≤T) (side : Bool) (k : Keys) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Full) (domain : g.keyLen∈g.cipher.msgLens) (target : At T j s.1.1 k)
    (registered : AKEOnlineRegisteredJournal.Good s.1) (unique : determines false s.1.1.registry) :
    (deliver (AKETicketUserHybrid.driver g T n (AKETicketRecipientPort.stageIndex j side))
      pf (uniformWord g.keyLen) static ideal q s).map (project T j)=
    deliver (AKEOnlineCPAClient.driver g T n j (AKETicketCPA.oracle g k side)) pf (uniformWord g.keyLen)
      static ideal q (erase T j s) := by
  exact AKEOnlineClientGame.transition g T n j hj side k pf ideal q s domain target registered unique
