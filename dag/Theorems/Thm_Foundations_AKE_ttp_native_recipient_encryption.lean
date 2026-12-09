import Definitions.Def_Foundations_AKEOnlineTicketExchange

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing AKEPartner AKEOnlineTickets AKETicketCPA
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute CSM NonceRouteWorkspace
open AKEOnlineTicketExchange

theorem Foundations.AKE.ttp_native_recipient_encryption (g : Scheme) (u : Keys) (b protect : Bool) (B : ℕ) (k peer rp rq st : W)
    (fit : (encodeTuple [saved u.auth peer rp rq st,k]).length≤B)
    (bound : (g.E.machine Cipher.Alg.enc).time≤B) (sign : (g.M.machine MAC.Alg.sign).time≤B)
    (room : 2*(g.E.machine Cipher.Alg.enc).time+1+(saved u.auth peer rp rq st).length≤B)
    (key : k.length=g.keyLen) (dom : g.keyLen∈g.cipher.msgLens) :
    Relay.FwdRuns (oracle g u b) (handler g protect B) (Inline.layout k [] (saved u.auth peer rp rq st))
      (fun v => (issue g u (if b && protect then dummy g else k) peer rp rq).map fun t =>
        (Inline.layout k (encodeTuple [t.cipher,t.tag]) st,v)) := by
  exact AKEOnlineTicketExchange.genuine_port g u b protect B k peer rp rq st fit bound sign room key dom
