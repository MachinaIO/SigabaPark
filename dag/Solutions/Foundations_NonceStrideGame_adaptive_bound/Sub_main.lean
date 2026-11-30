import Definitions.Def_Foundations_NonceStrideGame

open Foundations SigabaNeo Cslib Foundations.NonceCounterWire
open Foundations.NonceCounterSchedule.Game

theorem solution (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (I : Impl PRF.sig)
    (hf : PRF.WellFormed F I) (hk : p.keyLen=F.keyLen) (hn : 2^v*L ≤ 2^F.inLen) (ho : 0<F.outLen)
    (hm : ∀ x, Cipher.IsMsg p x → x.length ≤ L*F.outLen) (A : Machine 1) :
    (∀ b, ProbOracleComp.IsQueryBounded (program (params p v) F L hn b A) (A.time*L)) ∧
    ∃ b : Bool, |outputsOne (NonceCipher.ncpaExp (params p v) (NonceStrideCipher.impl p F v L I) false A) -
      outputsOne (NonceCipher.ncpaExp (params p v) (NonceStrideCipher.impl p F v L I) true A)| ≤
      2*|outputsOne (experiment (params p v) F L hn (PRF.realFun F I) b A) -
      outputsOne (experiment (params p v) F L hn (PRF.idealFun F) b A)| := by
  refine ⟨fun b => cost _ _ _ _ b (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1 [],?_⟩
  obtain ⟨b,h⟩ := advantage (params p v) F I L hn hm A
  refine ⟨b,?_⟩
  have eqn (c : Bool) : outputsOne (NonceCipher.ncpaExp (params p v) (NonceStrideCipher.impl p F v L I) c A) =
      outputsOne (hybrid (params p v) F L hn (PRF.realFun F I) c A) := by
    rw [← NonceStrideGame.real p F v L I hf hk hn ho c A]
    unfold outputsOne prob
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [eqn,eqn]
  exact h
