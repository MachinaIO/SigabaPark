import Definitions.Def_Foundations_GenericLogLazy
import CslibFrontier.Crypto.Computational.GenericGroup.BabyStepGiantStep

open Foundations Cslib Cslib.Crypto.GenericGroup

theorem solution (q : ℕ) [NeZero q] (S : Type) [Fintype S] [Nonempty S] [DecidableEq S] :
    ∃ A : GenericLogLazy.Adv q S,
      (∀ g u, (A g u).IsQueryBounded (2 * Nat.sqrt (q-1)) ∧
        (A g u).QueriesSatisfy GroupQuery.IsProduct) ∧
      ∀ (L : ZMod q ↪ S) (x : ZMod q), GenericLogLazy.real L x A = PMF.pure x := by
  let m := Nat.sqrt (q-1)+1
  refine ⟨babyStepGiantStep m m, ?_, ?_⟩
  · intro g u
    refine ⟨?_, queriesSatisfy_babyStepGiantStep m m g u⟩
    simpa [m, two_mul] using isQueryBounded_babyStepGiantStep (q := q) m m g u
  · intro L x
    change OracleComp.evalWith _ _ = _
    rw [OracleComp.evalWith_pure_oracle]
    exact congrArg PMF.pure (babyStepGiantStep_sqrt L.injective x).1
