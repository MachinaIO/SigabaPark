import Definitions.Def_Foundations_OneAssociatedChoice

open Foundations SigabaNeo Cslib Turing
open Foundations.OneAssociatedGame (W)
open Foundations.OneAssociatedChoice

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Cipher.Params) (E : Impl Cipher.sig)
    (B T lim : ℕ) (right : Bool) (ke l r d : W) (hp : (Cipher.paramsWord p).length≤B) (hk : ke.length≤B)
    (hl : l.length≤B) (hr : r.length≤B) (hd : d.length≤B) (ht : (E.machine Cipher.Alg.enc).time≤B)
    (hq : (encodeTuple [l,r,d]).length≤T)
    (bounded : ∀ x u z, z∈(O (0,x) u).support → z.1.length≤lim) :
    let M := core B right p E ke
    let q := encodeTuple [l,r,d]
    Relay.FwdRuns O (OneAssociatedExchange.handler M T lim) (Inline.layout q [] [])
      (fun u => (Cipher.enc p E ke (if right then r else l)).bind fun c => (O (0,encodeTuple [c,d]) u).map fun z =>
        let w := encodeTuple [c,z.1]
        (Inline.layout q w (encodeTuple [encodeTuple [w,d]]),z.2)) := by
  exact OneAssociatedChoice.challenge O p E B T lim right ke l r d hp hk hl hr hd ht hq bounded
