import Definitions.Def_Foundations_NonceStrideGame

open Foundations SigabaNeo Cslib Foundations.NonceCounterWire
open Foundations.NonceCounterSchedule.Game

theorem Foundations.NonceStrideGame.adaptive_bound (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (I : Impl PRF.sig)
    (hf : PRF.WellFormed F I) (hk : p.keyLen=F.keyLen) (hn : 2^v*L ≤ 2^F.inLen) (ho : 0<F.outLen)
    (hm : ∀ x, Cipher.IsMsg p x → x.length ≤ L*F.outLen) (A : Machine 1) :
    (∀ b, ProbOracleComp.IsQueryBounded (program (params p v) F L hn b A) (A.time*L)) ∧
    ∃ b : Bool, |outputsOne (NonceCipher.ncpaExp (params p v) (NonceStrideCipher.impl p F v L I) false A) -
      outputsOne (NonceCipher.ncpaExp (params p v) (NonceStrideCipher.impl p F v L I) true A)| ≤
      2*|outputsOne (experiment (params p v) F L hn (PRF.realFun F I) b A) -
      outputsOne (experiment (params p v) F L hn (PRF.idealFun F) b A)| := by
  sorry
