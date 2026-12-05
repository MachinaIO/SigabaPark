import Definitions.Def_Foundations_AKEOnlineMACExchange

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing AKEPartner
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute CSM NonceRouteWorkspace
open AKEOnlineTickets
open MerkleBounds
open AKEOnlineMACExchange

theorem Foundations.AKE.ttp_native_mac_resources : ∃ K e : ℕ, ∀ (B : ℕ) (op : Fin 2),
    let R := routine op (3*B+3) B
    R.time+Fintype.card R.State≤K*(B+1)^e := by
  exact AKEOnlineMACExchange.resources
