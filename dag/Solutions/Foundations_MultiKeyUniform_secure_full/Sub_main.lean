import Definitions.Def_Foundations_MultiKeyUniform

open Foundations SigabaNeo Cslib Foundations.MultiKeyFixedIndex

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig) (sec : ℕ)
    (hss : Cipher.SemanticallySecure p I)
    (hbudget : 2^sec*(2^sec)^2*budget p (2^sec) (I.machine Cipher.Alg.enc).time
      (I.machine Cipher.Alg.enc).cost ≤ 2^p.secBits) :
    ∀ A : Machine 1, IndistBits sec A.cost (outputsOne (MultiKeyFixedGame.multi p I A false))
      (outputsOne (MultiKeyFixedGame.multi p I A true)) := by
  exact MultiKeyUniform.secure p I sec hss hbudget
