import Definitions.Def_Foundations_AssociatedEtMPrivacy

open SigabaNeo Foundations Foundations.AssociatedEtMForge Foundations.AssociatedEtMPrivacy

theorem solution (p : AEAD.Params) (A : Impl AEAD.sig) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (k ke km : W) (b : Bool)
    (hm : E.msgLens = p.msgLens) (hn : E.nonceLen = p.nonceLen)
    (he : ∀ m d N, AEAD.enc p A k m d N = AssociatedEtMHost.encrypt E I M J ke km m d N)
    (D : Machine 1) :
    D.runWith (router p M J km (NonceCipher.ncpaOracle E I b ke)) (AEAD.paramsWord p) [] =
      D.runWith (AEAD.cpaOracle p A b k) (AEAD.paramsWord p) [] := by
  rw [same p A E I M J k ke km b hm hn he]
