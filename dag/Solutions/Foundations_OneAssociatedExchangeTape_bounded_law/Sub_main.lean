import Definitions.Def_Foundations_OneAssociatedExchangeTape

open Foundations SigabaNeo Tape Tape.Prog Cslib Turing HashSignS EtMR
open SaltedForwardViews (ready)
open OneAssociatedGame (W)
open OneAssociatedExchangeTape

theorem solution (N : ℕ) (req c d tag : W) (hc : c.length≤N) (hd : d.length≤N) (ht : tag.length≤N) :
    let w := encodeTuple [c,tag]
    (finish N).run (Function.update (ready (encodeTuple [c,d]) req) 37 tag)=
      lv w (encodeTuple [encodeTuple [w,d]]) := by
  exact OneAssociatedExchangeTape.law N req c d tag hc hd ht
