import Definitions.Def_Foundations_AKEOnlineTicketExchange

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing AKEPartner AKEOnlineTickets AKETicketCPA
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute CSM NonceRouteWorkspace
open AKEOnlineTicketExchange

theorem Foundations.AKE.ttp_native_recipient_resources : ∃ K e : ℕ, ∀ (g : Scheme) (protect : Bool) (B : ℕ),
    let R := handler g protect B
    R.time + Fintype.card R.State ≤
      K*(B+g.keyLen+(MAC.paramsWord g.mac).length+(g.M.machine MAC.Alg.sign).cost+1)^e := by
  exact AKEOnlineTicketExchange.resources
