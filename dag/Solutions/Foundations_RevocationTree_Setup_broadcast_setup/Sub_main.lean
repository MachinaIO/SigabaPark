import Definitions.Def_Foundations_RevocationTreeSetup

open SigabaNeo Foundations Foundations.RevocationTree Foundations.RevocationTree.Setup

theorem solution (h : ℕ) (f : Leaf h → Bool)
    (p q : Cipher.Params) (I J : Impl Cipher.sig) (m : Word) :
    (nodes h).Nodup ∧ (nodes h).length + 1 = 2^(h+1) ∧
    (tableMachine h p.keyLen).cost ≤ GGMHM.KM * (3*((nodes h).length*p.keyLen)+2)^2 ∧
    (bits q.keyLen).cost ≤ GGMHM.KM * (3*q.keyLen+2)^2 ∧
    (∀ tape ∈ ((tableMachine h p.keyLen).run []).support, ∀ u : Word, u.length ≤ h →
      (tableKey h p.keyLen tape u).length = p.keyLen) ∧
    send h f p q I J m = (independent p.keyLen (nodes h)).bind fun ks =>
      encrypt h f p q I J (tableKey h p.keyLen ks.flatten) m := by
  exact ⟨nodes_nodup h, nodes_length h, bits_cost _, bits_cost _,
    fun tape ht u hu => key_length h p.keyLen tape u ht hu, send_law ..⟩
