import Definitions.Def_Foundations_Cipher_Perfect

open SigabaNeo Foundations

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig)
    (h : Cipher.PerfectlySecure p I) :
    (∀ A : Machine 1, Cipher.ssExp p I false A = Cipher.ssExp p I true A) ∧
      Cipher.SemanticallySecure p I := ⟨Cipher.ssExp_eq_of_perfectlySecure p I h, Cipher.semanticallySecure_of_perfectlySecure p I h⟩
