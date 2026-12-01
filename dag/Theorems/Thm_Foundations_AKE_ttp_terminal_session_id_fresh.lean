import Definitions.Def_Foundations_AKEOnlineTerminalSessions

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineDriver AKEOnlineTickets
open AKEOnlineCipherHybrid AKEOnlineBlindDelivery
open AKEOnlineTerminalSessions

theorem Foundations.AKE.ttp_terminal_session_id_fresh (g : Scheme) (T n : ℕ) (left right : Bool) (s : Raw × List Record)
    (q : Fin 7 × W) (r : Event × Raw) (inv : Invariant s) (f : Finish) (hf : r.1.finished=some f)
    (hr : r∈((machine g T n left right).step q s.1).support) : ∀ rec∈s.2,rec.inst.sid≠f.sid := by
  exact AKEOnlineTerminalSessions.fresh_sid g T n left right s q r inv f hf hr
