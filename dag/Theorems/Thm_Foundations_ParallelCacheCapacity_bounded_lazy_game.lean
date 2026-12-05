import Definitions.Def_Foundations_ParallelCacheCapacity

open Foundations SigabaNeo Cslib Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.NonceSealTape Foundations.FeistelCachePorts Foundations.FeistelCacheTables Foundations.ParallelCacheCapacity
open Foundations.ParallelCachedSession (session)

theorem Foundations.ParallelCacheCapacity.bounded_lazy_game {p L n : ℕ} [NeZero p] (address : ParallelMACGame.Idx p L → W) (v : W → W)
    (a : Tree (ParallelMACGame.Msg p L) (Block n)) (Q : ℕ) (h : a.IsQueryBounded Q) :
    (ProbOracleComp.runWith (joint Q n (ParallelOuterCache.parts n) 1 (host v)) (session address a) (ROM.empty,())).map Prod.fst=
      (Probability.PMF.uniformOfFintype (Block n → Block n)).map fun g =>
        [(transcript (g ∘ ParallelMACGame.hash (fun z => PRF.wordFun n (v (address z)))) a).1] := by
  sorry
