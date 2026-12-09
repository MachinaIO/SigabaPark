import Definitions.Def_Foundations_AKEOnlineMACExchange

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing AKEPartner
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute CSM NonceRouteWorkspace
open AKEOnlineTickets
open AKEOnlineMACExchange

theorem Foundations.AKE.ttp_native_mac_verification (g : Scheme) (k peer p q c t st : W) (B : ℕ)
    (fit : (encodeTuple [st,encodeTuple [message peer p q c,t]]).length≤B) :
    let m := message peer p q c
    let pkt := encodeTuple [m,t]
    Relay.FwdRuns (MAC.vqOracle g.mac g.M k) (routine MAC.verifyOp (3*B+3) B) (Inline.layout pkt [] st)
      (fun u => if MAC.IsMsg g.mac m ∧ (m,t)∉u.1 then
        (MAC.accepts g.mac g.M k m t).map fun b => (Inline.layout pkt (encBit b) st,(u.1,u.2 || b))
        else PMF.pure (Inline.layout pkt [] st,u)) := by
  exact AKEOnlineMACExchange.verification g k peer p q c t st B fit
