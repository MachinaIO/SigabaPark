import Definitions.Def_Foundations_CoinLog_PipeCost

open SigabaNeo Foundations Cslib Turing

theorem solution :
    ∃ K : ℕ, ∀ (k n : ℕ) (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
      (F : Machine), ∃ B : Machine, B.cost ≤ K * (Machine.ofPTM N T).cost * F.cost ∧
        ∀ x, B.run x = (CoinLog.twoPassC N stop T (N.initialConfig x)).bind
          fun cc => F.run (encodeTuple [cc.1.tapes.output, cc.2.tapes.output]) :=
  Foundations.Pipe.pipeline_main
