import Definitions.Def_Foundations_ParallelLazyGame

open Foundations SigabaNeo Cslib Foundations.NonceSealTape Foundations.FeistelCacheTables Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.ParallelLazyGame

theorem Foundations.ParallelLazyGame.lazy_message_game {p L n : ℕ} [NeZero p] (address : ParallelMACGame.Idx p L → W) (v : W → W)
    (a : Tree (ParallelMACGame.Msg p L) (Block n)) :
    let game := ParallelCachedSession.session address a
    (ProbOracleComp.runWith (FeistelCacheMachine.full n (ParallelOuterCache.parts n) 1 (host v)) game (ROM.empty,())).map Prod.fst=
      (Probability.PMF.uniformOfFintype (Block n → Block n)).map fun g =>
        [(transcript (g ∘ ParallelMACGame.hash (fun z => PRF.wordFun n (v (address z)))) a).1] := by
  sorry
