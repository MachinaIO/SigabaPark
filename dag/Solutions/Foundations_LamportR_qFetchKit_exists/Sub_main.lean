import Definitions.Def_Foundations_QFetch

open SigabaNeo Foundations

theorem solution :
    ∃ c : ℕ → ℕ → ℕ → ℕ, Nonempty (Foundations.LamportR.QFetchKit c) :=
  ⟨QFetch.fetchC, ⟨QFetch.kit⟩⟩
