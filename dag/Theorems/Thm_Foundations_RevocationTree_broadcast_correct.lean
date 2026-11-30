import Definitions.Def_Foundations_RevocationTreeBroadcast

open Foundations Foundations.RevocationTree SigabaNeo

theorem Foundations.RevocationTree.broadcast_correct (h : ℕ) (f : Leaf h → Bool) (x : Leaf h)
    (p q : Cipher.Params) (I J : Impl Cipher.sig) (keys : Word → Word)
    (hw : Cipher.Correct p I) (hb : Cipher.Correct q J)
    (hkeys : ∀ u, (keys u).length = p.keyLen) (hlen : q.keyLen ∈ p.msgLens)
    (m : Word) (hm : Cipher.IsMsg q m) (ct : Ciphertext)
    (hc : ct ∈ (encrypt h f p q I J keys m).support) :
    decrypt (path h x) p q I J keys ct = PMF.pure (if f x then none else some m) := by
  sorry
