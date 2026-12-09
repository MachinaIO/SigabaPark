import Definitions.Def_Foundations_AKEOnlineMACExchange

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing AKEPartner
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute CSM NonceRouteWorkspace
open AKEOnlineTickets
open AKEOnlineMACExchange

theorem Foundations.AKE.ttp_native_mac_signing (g : Scheme) (k peer p q c st : W) (B : ℕ)
    (domain : MAC.IsMsg g.mac (message peer p q c)) (fit : (encodeTuple [st,message peer p q c]).length≤B)
    (sign : (g.M.machine MAC.Alg.sign).time≤B) :
    Relay.FwdRuns (MAC.vqOracle g.mac g.M k) (routine MAC.signOp (3*B+3) B)
      (Inline.layout (message peer p q c) [] st)
      (fun u => (MAC.sign g.mac g.M k (message peer p q c)).map fun t =>
        (Inline.layout (message peer p q c) t st,(u.1++[(message peer p q c,t)],u.2))) := by
  exact AKEOnlineMACExchange.signing g k peer p q c st B domain fit sign
