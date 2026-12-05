import Definitions.Def_Foundations_OneAssociatedSealTape

open Foundations SigabaNeo Foundations.OneAssociatedGame Foundations.OneAssociatedSealTape

theorem solution (B : ℕ) (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (ke km m d : W)
    (hp : (Cipher.paramsWord p.cipher).length≤B) (hm : (MAC.paramsWord p.mac).length≤B)
    (he : ke.length≤B) (hk : km.length≤B) (hmsg : m.length≤B) (hd : d.length≤B)
    (hc : (E.machine Cipher.Alg.enc).time≤B) (ht : (M.machine MAC.Alg.sign).time≤B) :
    (machine B p E M ke km).run (encodeTuple [m,d]) =
      (OneAssociatedGame.encrypt p E M (ke,km) m d).map (fun w => encodeTuple [w,encodeTuple [w,d]]) ∧
    (machine B p E M ke km).cost ≤ budget B (E.machine Cipher.Alg.enc).cost (M.machine MAC.Alg.sign).cost := by
  exact ⟨OneAssociatedSealTape.law B p E M ke km m d hp hm he hk hmsg hd hc ht,OneAssociatedSealTape.cost B p E M ke km⟩
