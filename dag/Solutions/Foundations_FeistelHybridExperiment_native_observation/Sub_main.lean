import Definitions.Def_Foundations_FeistelHybridExperiment

open Foundations SigabaNeo Cslib Crypto.LubyRackoff Foundations.FeistelThreeGame Foundations.FeistelHybridRounds Foundations.FeistelHybridChallenger Foundations.FeistelHybridExperiment

theorem solution (u k n : ℕ) (hn : 0<n) (F : Fin 3 → BitString n → BitString n) (A : Machine 1) :
    (machine n A).cost≤factor n*A.cost ∧
    ((machine n A).runWith (oracle (lift F)) (BlockCipher.paramsWord (bcParams u k n)) ()).map FeistelNativeGame.bit =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        fun x => PMF.pure (feistel3 (F 0) (F 1) (F 2) x)) (observer u k n A) := by
  exact FeistelHybridExperiment.observed u k n hn F A
