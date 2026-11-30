import Definitions.Def_Foundations_NonceCounterQueryBound

open Foundations SigabaNeo Cslib Foundations.NonceCounterSchedule.Game

theorem solution (p : NonceCipher.Params) (F : PRF.Params)
    (I : Impl PRF.sig) (L : ℕ) (hn : 2^p.nonceLen*L ≤ 2^F.inLen)
    (hm : ∀ x, NonceCipher.IsMsg p x → x.length ≤ L*F.outLen) (A : Machine 1) :
    ideal p F.inLen L F.outLen hn false A = ideal p F.inLen L F.outLen hn true A ∧
    (∀ b, ProbOracleComp.IsQueryBounded (program p F L hn b A) (A.time*L)) ∧
    ∃ b : Bool, |outputsOne (hybrid p F L hn (PRF.realFun F I) false A) -
      outputsOne (hybrid p F L hn (PRF.realFun F I) true A)| ≤
      2*|outputsOne (experiment p F L hn (PRF.realFun F I) b A) -
        outputsOne (experiment p F L hn (PRF.idealFun F) b A)| := by
  refine ⟨ideal_equal _ _ _ _ _ hm A,fun b => ?_,advantage p F I L hn hm A⟩
  exact cost p F L hn b (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1 []
