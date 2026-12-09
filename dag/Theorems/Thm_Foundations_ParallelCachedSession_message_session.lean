import Definitions.Def_Foundations_ParallelCachedSession

open Foundations SigabaNeo Cslib Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.HashIndexedXor Foundations.ParallelMACGame Foundations.ParallelCachedSession

theorem Foundations.ParallelCachedSession.message_session {p L n : ℕ} [NeZero p] (address : Idx p L → W) (g : Block n → Block n) (v : W → W)
    (a : Tree (Msg p L) (Block n)) :
    ProbOracleComp.runWith (FeistelHybridRounds.oracle (ParallelOuterCache.ports n g v)) (session address a) ()=
      PMF.pure ([(transcript (g ∘ hash (fun z => PRF.wordFun n (v (address z)))) a).1],()) := by
  sorry
