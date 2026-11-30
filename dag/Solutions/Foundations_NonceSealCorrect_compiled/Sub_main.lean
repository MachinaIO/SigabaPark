import Definitions.Def_Foundations_NonceSealCorrect

open SigabaNeo Foundations Foundations.NonceSealTape Foundations.NonceSealImpl

theorem solution (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ)
    (hn : E.nonceLen = M.nonceLen) (domain : NonceSealCorrect.AuthDomain E I M ad)
    (hE : NonceCipher.Correct E I) (hM : NonceMAC.Correct M J) :
    let p := params s E M ad
    AEAD.Correct p (impl p E I M J) ∧ AEAD.cost (impl p E I M J) ≤ NonceSealCost.total p E I M J := by
  exact ⟨NonceSealCorrect.correct s E I M J ad hn domain hE hM,NonceSealCost.impl_cost ..⟩
