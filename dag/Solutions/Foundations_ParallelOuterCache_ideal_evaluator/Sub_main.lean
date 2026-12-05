import Definitions.Def_Foundations_ParallelOuterCache

open Foundations SigabaNeo Cslib Foundations.NonceSealTape Foundations.FeistelCacheTables Foundations.ParallelOuterCache

theorem solution (n : ℕ) (v : W → W) (hv : ∀ q,(v q).length≤n) (A : Machine 3) (x : W) :
    (machine n A).cost ≤ FeistelCacheMachine.factor A.time n (parts n) 1 * A.cost ∧
    ((machine n A).runWith (host v) x ()).map Prod.fst =
      (Probability.PMF.uniformOfFintype (BitString n → BitString n)).bind fun g =>
        (A.runWith (FeistelHybridRounds.oracle (ports n g v)) x ()).map Prod.fst := by
  exact ⟨FeistelCacheMachine.cost n (parts n) 1 A,run n v hv A x⟩
