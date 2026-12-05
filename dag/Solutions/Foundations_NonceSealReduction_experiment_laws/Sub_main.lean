import Definitions.Def_Foundations_NonceSealReduction

open SigabaNeo Foundations Foundations.NonceSealImpl

theorem solution (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (hn : E.nonceLen=M.nonceLen)
    (dom : NonceSealCorrect.AuthDomain E I M ad) (A : Machine 1) (b : Bool) :
    let p := params s E M ad
    AEAD.cpaExp p (impl p E I M J) b A =
      ((uniformWord E.keyLen).bind fun ke => (uniformWord M.keyLen).bind fun km =>
        A.runWith (AssociatedEtMPrivacy.router p M J km (NonceCipher.ncpaOracle E I b ke)) (AEAD.paramsWord p) []) ∧
    prob (AEAD.ciExp p (impl p E I M J) A) (·=true) ≤
      prob ((uniformWord M.keyLen).bind (fun km => (uniformWord E.keyLen).bind
        (fun ke => NonceSealReduction.routed s E I M J ad ke km A))) (·=true) := by
  exact ⟨NonceSealPrivacy.averaged s E I M J ad b A,NonceSealReduction.averaged s E I M J ad hn dom A⟩
