import Definitions.Def_Foundations_MultiKeyFixedGame

open Foundations SigabaNeo Cslib Foundations.MultiKeyFixedGame

theorem Foundations.MultiKeyFixedGame.native_reduction (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine 1) (Q : ℕ) (ht : 0 < Q)
    (hP : ProbOracleComp.IsQueryBounded (A.machine.runOracle A.time (Cipher.paramsWord p)) Q) :
    ∃ j : Fin Q,
      let B := MultiKeyFixedIndex.machine p I (I.machine Cipher.Alg.enc).time j A
      B.cost ≤ MultiKeyFixedIndex.budget p A.time (I.machine Cipher.Alg.enc).time (I.machine Cipher.Alg.enc).cost*A.cost ∧
      |outputsOne (multi p I A false)-outputsOne (multi p I A true)| ≤
        Q*|outputsOne (Cipher.ssExp p I false B)-outputsOne (Cipher.ssExp p I true B)| := by
  sorry
