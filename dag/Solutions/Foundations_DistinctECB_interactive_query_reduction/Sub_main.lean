import Definitions.Def_Foundations_DistinctECBQueryBound

open Foundations SigabaNeo Cslib Foundations.DistinctECB.Game Foundations.PRFOutputBlocks

theorem solution (s : ℕ) (p : BlockCipher.Params)
    (E : Impl BlockCipher.sig) (L : ℕ) (A : Machine 1) :
    (∀ t (e f : Fin t ↪ BitString p.blockLen), 0 < p.blockLen → t ≤ L →
      parse p.blockLen L (encodeTuple [(points e).flatten,(points f).flatten]) = some ⟨t,e,f⟩) ∧
    (∀ b, ProbOracleComp.IsQueryBounded (program s p L b A) L) ∧
    ∃ b : Bool, |outputsOne (realExp s p E L false A) - outputsOne (realExp s p E L true A)| ≤
      2*|outputsOne (experiment s p L (BlockCipher.realPerm p E) b A) -
        outputsOne (experiment s p L (BlockCipher.idealPerm p) b A)| := by
  refine ⟨fun t e f hn ht => parse_complete _ _ _ hn ht e f,fun b => cost _ _ _ _ false,?_⟩
  simpa only [experiment_eq] using advantage s p E L A
