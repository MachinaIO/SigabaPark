import Definitions.Def_Foundations_CoinLogPTM
import SigabaNeo.Trusted.Primitive

open SigabaNeo Foundations Cslib Turing

theorem Foundations.CoinLog.twoPass_pipeline :
    ∃ K : ℕ, ∀ (k n : ℕ) (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
      (F : Machine), ∃ B : Machine, B.cost ≤ K * (Machine.ofPTM N T).cost * F.cost ∧
        ∀ x, B.run x = (CoinLog.twoPassC N stop T (N.initialConfig x)).bind
          fun cc => F.run (encodeTuple [cc.1.tapes.output, cc.2.tapes.output]) := by
  sorry
