import Definitions.Def_Foundations_NonceRouteBits

open SigabaNeo Foundations Foundations.NonceSealImpl Foundations.NonceRouteReduction

theorem solution :
    ∃ K : ℕ, K = CSM.RedJointCost.factorFor 1 1 ∧
    ∀ (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
      (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (A : Machine 1),
      NonceCipher.NCPASecure E I →
      let p := params s E M ad
      let Z := impl p E I M J
      let Y := NonceRouteAdaptive.workload p A.time (I.machine NonceCipher.Alg.enc).time M J
        (List.replicate M.keyLen false)
      IndistBits E.secBits (fixFactor (AEAD.paramsWord p).length * K * Y^20 * A.cost)
        (outputsOne (AEAD.cpaExp p Z false A)) (outputsOne (AEAD.cpaExp p Z true A)) := by
  exact ⟨_, rfl, fun s E I M J ad A sec => NonceRouteBits.privacy s E I M J ad A sec⟩
