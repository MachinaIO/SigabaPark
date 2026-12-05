import Definitions.Def_Foundations_OneAssociatedRequest

open Foundations SigabaNeo OneAssociatedGame OneAssociatedRequest

theorem solution (B : ℕ) (p : Cipher.Params) (E : Impl Cipher.sig) (ke m d : W)
    (hp : (Cipher.paramsWord p).length≤B) (hk : ke.length≤B) (hm : m.length≤B) (hd : d.length≤B)
    (ht : (E.machine Cipher.Alg.enc).time≤B) :
    (machine B p E ke).run (encodeTuple [m,d])=(Cipher.enc p E ke m).map
      (fun c => encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]) ∧
    (machine B p E ke).cost≤budget B (E.machine Cipher.Alg.enc).cost := by
  exact ⟨OneAssociatedRequest.law B p E ke m d hp hk hm hd ht,OneAssociatedRequest.cost B p E ke⟩
