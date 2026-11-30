import Definitions.Def_Foundations_NonceComposition

open SigabaNeo Foundations Foundations.NonceSealImpl Foundations.NonceComposition

theorem solution (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ)
    (hn : E.nonceLen=M.nonceLen) (dom : NonceSealCorrect.AuthDomain E I M ad)
    (hE : NonceCipher.Correct E I) (hM : NonceMAC.Correct M J)
    (secE : NonceCipher.NCPASecure E I) (secM : NonceMAC.Secure M J) :
    let p := params s E M ad
    let Z := impl p E I M J
    AEAD.Correct p Z ∧ AEAD.cost Z ≤ NonceSealCost.total p E I M J ∧
    (∀ A : Machine 1, IndistBits E.secBits (privacyCost s E I M J ad A)
      (outputsOne (AEAD.cpaExp p Z false A)) (outputsOne (AEAD.cpaExp p Z true A)) ∧
      WinBits M.secBits (integrityCost s E I M J ad A) (prob (AEAD.ciExp p Z A) (·=true))) ∧
    ((∀ A : Machine 1, A.cost<2^s → 2^s*privacyCost s E I M J ad A ≤ 2^E.secBits*A.cost) →
     (∀ A : Machine 1, A.cost<2^s → 2^s*integrityCost s E I M J ad A ≤ 2^M.secBits*A.cost) →
      AEAD.CPASecure p Z ∧ AEAD.CISecure p Z) := by
  exact ⟨NonceSealCorrect.correct s E I M J ad hn dom hE hM,NonceSealCost.impl_cost ..,
    costs s E I M J ad hn dom secE secM,secure s E I M J ad hn dom secE secM⟩
