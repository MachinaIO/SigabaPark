import Definitions.Def_Foundations_GenericLogLazy
import CslibFrontier.Crypto.Computational.GenericGroup.BabyStepGiantStep

open Foundations Cslib Cslib.Crypto.GenericGroup

theorem Foundations.GenericSquare.query_bound (q : ℕ) [NeZero q] (S : Type) [Fintype S] [Nonempty S] [DecidableEq S] :
    ∃ A : GenericLogLazy.Adv q S,
      (∀ g u, (A g u).IsQueryBounded (2 * Nat.sqrt (q-1)) ∧
        (A g u).QueriesSatisfy GroupQuery.IsProduct) ∧
      ∀ (L : ZMod q ↪ S) (x : ZMod q), GenericLogLazy.real L x A = PMF.pure x := by
  sorry
