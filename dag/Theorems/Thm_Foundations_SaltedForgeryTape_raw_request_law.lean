import Definitions.Def_Foundations_SaltedForgeryTape

open Foundations Foundations.SaltedForgeryTape SigabaNeo
open Foundations.SaltedSignatureTape (W payload)

theorem Foundations.SaltedForgeryTape.raw_request_law (mode : Bool) (b k : ℕ) (H : Machine) (m : W)
    (hm : m.length≤b) (hk : k≤b) (ht : H.time≤b) :
    (request mode b k H).run m = (uniformWord k).bind fun r =>
      (H.run (encodeTuple [m,r])).map (fun h => encodeTuple [payload mode r h,r]) := by
  sorry
