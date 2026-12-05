import Definitions.Def_Foundations_GenericLogLift

open Foundations SigabaNeo

theorem Foundations.GenericLogLift.generic_discrete_log_bound
    {q : ℕ} [Fact q.Prime] {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (e : ZMod q ↪ S) (T : ℕ) (coins : PMF (GenericLogLazy.Adv q S))
    (bounded : ∀ A ∈ coins.support, ∀ g u, (A g u).IsQueryBounded T) :
    (coins.bind (GenericLogLift.win e)) true ≤ (((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / q := by
  sorry
