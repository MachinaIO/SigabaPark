import Definitions.Def_Foundations_NonceRouteCipher

open SigabaNeo Foundations Foundations.NonceRouteCipher

theorem solution (N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke : List Bool)
    (hp : (NonceCipher.paramsWord E).length ≤ N) (hk : ke.length ≤ N)
    (ht : (I.machine NonceCipher.Alg.enc).time ≤ N) :
    (machine N E I ke).cost ≤ budget N (I.machine NonceCipher.Alg.enc).cost ∧
      ∀ (m d iv log : List Bool), m.length ≤ N → d.length ≤ N → iv.length ≤ N → log.length ≤ N →
        (machine N E I ke).run (encodeTuple [m,d,iv,log]) =
          (NonceCipher.enc E I ke m iv).map (fun c =>
            encodeTuple [encodeTuple [encodeTuple [c,d],iv],encodeTuple [[true],c,log]]) := by
  exact ⟨cost N E I ke hp hk ht, fun m d iv log hm hd hi hs =>
    law N E I ke m d iv log hm hd hi hs hp hk ht⟩
