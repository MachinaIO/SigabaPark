import Definitions.Def_Foundations_NonceIntegrityReduction

open SigabaNeo Foundations Foundations.NonceSealImpl Foundations.NonceIntegrityReduction

theorem solution (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (A : Machine 1)
    (hn : E.nonceLen=M.nonceLen) (dom : NonceSealCorrect.AuthDomain E I M ad) :
    let p := params s E M ad
    let R := (J.machine NonceMAC.Alg.sign).time
    (prob (AEAD.ciExp p (impl p E I M J) A) (·=true) ≤
      prob ((uniformWord E.keyLen).bind fun ke => NonceMAC.forgeExp M J (adversary p R E I ke A)) (·=true)) ∧
    ∀ ke, ke.length=E.keyLen → (adversary p R E I ke A).cost ≤ costBound p R E I A := by
  exact ⟨averaged s E I M J ad A hn dom,fun ke hk => cost _ _ _ _ ke A hk⟩
