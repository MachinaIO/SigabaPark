import Definitions.Def_Foundations_MultiKeyFixedGame

open Foundations SigabaNeo Cslib Foundations.MultiKeyFixedGame

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig) (sec : ℕ) (A : Machine 1)
    (hss : Cipher.SemanticallySecure p I)
    (hbudget : 2^sec*A.time^2*MultiKeyFixedIndex.budget p A.time (I.machine Cipher.Alg.enc).time
      (I.machine Cipher.Alg.enc).cost ≤ 2^p.secBits) :
    IndistBits sec A.cost (outputsOne (multi p I A false)) (outputsOne (multi p I A true)) := by
  exact MultiKeyFixedGame.bits p I sec A hss hbudget
