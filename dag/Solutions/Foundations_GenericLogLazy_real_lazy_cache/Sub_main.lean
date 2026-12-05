import Definitions.Def_Foundations_GenericLogLazy

open Foundations SigabaNeo

theorem solution
    {q : ℕ} [NeZero q] {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (e : ZMod q ↪ S) (a : ZMod q) (A : GenericLogLazy.Adv q S) (T : ℕ)
    (hq : ∀ g u, (A g u).IsQueryBounded T) :
    let run := (Cslib.OracleComp.interpret Cslib.RandomPermutation.answer
      (GenericLogLazy.compiled e a A)).run []
    (@Cslib.Probability.PMF.uniformOfFintype (ZMod q ↪ S) _ ⟨e⟩).bind
      (fun L => GenericLogLazy.real L a A) = run.map Prod.fst ∧
    ∀ z ∈ run.support, z.2.length ≤ 3*T+2 := by
  refine ⟨GenericLogLazy.real_eq_lazy e a A, ?_⟩
  rintro ⟨v, cache⟩ hv
  exact GenericLogLazy.cache_limit e a A T hq v cache hv
