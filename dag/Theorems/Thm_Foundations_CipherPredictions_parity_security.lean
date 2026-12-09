import Definitions.Def_Foundations_CipherGuessBounds

open Foundations SigabaNeo CipherFixedQuery

theorem Foundations.CipherPredictions.parity_security (p : Cipher.Params) (im : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p im)
    (n : ℕ) (hn : n+1 ∈ p.msgLens) (A : Machine) :
    |paritySuccess p im A n-1/2| ≤
      Real.sqrt ((factor im (n+1) : ℝ)*A.cost/2^p.secBits)/2 := by
  sorry
