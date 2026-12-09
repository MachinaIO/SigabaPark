import Definitions.Def_Foundations_NonceIntegrityBits

open SigabaNeo Foundations Foundations.NonceSealImpl Foundations.NonceIntegrityReduction

theorem solution :
    ∃ K : ℕ, K = CSM.RedJointCost.factorFor 2 1 ∧
    ∀ (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
      (ad : Finset ℕ) (A : Machine 1), E.nonceLen=M.nonceLen →
      NonceSealCorrect.AuthDomain E I M ad → NonceMAC.Secure M J →
      let p := params s E M ad
      let R := (J.machine NonceMAC.Alg.sign).time
      let U := upper p R E I A
      let Y := NonceTerminalCost.budget (cap p R E I A) R (AssociatedEtMForge.machine A.time)
      WinBits M.secBits (K*Y^20*((AssociatedEtMForge.budget A.time+29)*(2*(U+2)^2)*U))
        (prob (AEAD.ciExp p (impl p E I M J) A) (·=true)) := by
  exact ⟨_,rfl,fun s E I M J ad A hn dom sec => NonceIntegrityBits.integrity s E I M J ad A hn dom sec⟩
