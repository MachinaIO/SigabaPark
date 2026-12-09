import Definitions.Def_Foundations_GenericLogRange

open Foundations SigabaNeo

theorem solution
    {q : ℕ} [NeZero q] {S : Type} [Fintype S] [DecidableEq S]
    (e₀ : ZMod q ↪ S) (a : ZMod q) (A : GenericLogLazy.Adv q S) (T : ℕ)
    (h : ∀ g u, (A g u).IsQueryBounded T) :
    let μ := @Cslib.Probability.PMF.uniformOfFintype (ZMod q ↪ S) _ ⟨e₀⟩
    (μ.bind fun L => GenericLogLazy.real L a A) =
      μ.bind (fun e => (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind
        fun π => GenericLogLazy.real π.toEmbedding a (GenericLogRange.restrict e A)) ∧
    ∀ (e : ZMod q ↪ S) g u, ((GenericLogRange.restrict e A) g u).IsQueryBounded T := by
  exact ⟨GenericLogRange.mixed_eq e₀ a A, fun e => GenericLogRange.bounded e A T h⟩
