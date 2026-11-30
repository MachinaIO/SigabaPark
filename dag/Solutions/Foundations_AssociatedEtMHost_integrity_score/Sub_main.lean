import Definitions.Def_Foundations_AssociatedEtMScore

open SigabaNeo Foundations Foundations.AssociatedEtMForge Foundations.AssociatedEtMScore

theorem solution (p : AEAD.Params) (A : Impl AEAD.sig) (E : NonceCipher.Params)
    (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (k ke km : W) (r : Entry) (rs : List Entry) (hN : p.nonceLen = M.nonceLen)
    (hm : NonceMAC.IsMsg M (signed r).1)
    (hD : AEAD.dec p A k (cipher r).1 r.d r.nonce = decrypt E I M J ke km r) :
    prob (AEAD.ciWin p A k (rs.map cipher) (word (cipher r))) (· = true) ≤
    prob (NonceMAC.forgeryWins M J km (rs.reverse.map signed) (word (signed r))) (· = true) := by
  exact score p A E I M J k ke km r rs hN hm hD
