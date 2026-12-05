import Definitions.Def_Foundations_SaltedForgeryTape

open Foundations Foundations.SaltedForgeryTape SigabaNeo
open Foundations.SaltedSignatureTape (W payload)

theorem solution (mode : Bool) (b : ℕ) (H : Machine) (m sig r : W)
    (hm : m.length≤b) (hs : sig.length≤b) (hr : r.length≤b) (ht : H.time≤b) :
    (extract mode b H).run (encodeTuple [m,encodeTuple [sig,r]]) =
      (H.run (encodeTuple [m,r])).map fun h => encodeTuple [payload mode r h,sig] := by
  exact Foundations.SaltedForgeryTape.extractLaw mode b H m sig r hm hs hr ht
