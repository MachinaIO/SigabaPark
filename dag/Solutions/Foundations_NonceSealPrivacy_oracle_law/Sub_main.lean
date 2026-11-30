import Definitions.Def_Foundations_NonceSealPrivacy

open SigabaNeo Foundations Foundations.NonceSealTape Foundations.NonceSealImpl

theorem solution (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ)
    (ke km : W) (b : Bool) (D : Machine 1) (he : ke.length = E.keyLen) (hk : km.length = M.keyLen) :
    let p := params s E M ad
    D.runWith (AssociatedEtMPrivacy.router p M J km (NonceCipher.ncpaOracle E I b ke)) (AEAD.paramsWord p) [] =
      D.runWith (AEAD.cpaOracle p (impl p E I M J) b (ke++km)) (AEAD.paramsWord p) [] := by
  dsimp only
  rw [NonceSealPrivacy.same s E I M J ad ke km b he hk]
