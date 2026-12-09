import Definitions.Def_Foundations_OneAssociatedHostLaw

open Foundations
open SigabaNeo Cslib Turing OneAssociatedGame
open Foundations.OneAssociatedHostLaw

theorem solution (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (B T : ℕ) (right : Bool)
    (ke km l r d : W) (dom : OneAssociatedStop.Domain p E ke) (ml : Cipher.IsMsg p.cipher l)
    (mr : Cipher.IsMsg p.cipher r) (ad : d.length∈p.adLens) (hp : (Cipher.paramsWord p.cipher).length≤B)
    (hk : ke.length≤B) (hl : l.length≤B) (hr : r.length≤B) (hd : d.length≤B) (ht : (E.machine Cipher.Alg.enc).time≤B)
    (hq : (encodeTuple [l,r,d]).length≤T) :
    let M := OneAssociatedChoice.core B right p.cipher E ke
    let lim := (I.machine MAC.Alg.sign).time
    let q := encodeTuple [l,r,d]
    Relay.FwdRuns (MAC.signOracle p.mac I km) (OneAssociatedExchange.handler M T lim) (Inline.layout q [] [])
      (fun log => (Cipher.enc p.cipher E ke (if right then r else l)).bind fun c =>
        (MAC.sign p.mac I km (encodeTuple [c,d])).map fun tag =>
        let w := encodeTuple [c,tag]
        (Inline.layout q w (encodeTuple [encodeTuple [w,d]]),log++[(encodeTuple [c,d],tag)])) := by
  exact OneAssociatedHostLaw.coupled p E I B T right ke km l r d dom ml mr ad hp hk hl hr hd ht hq
