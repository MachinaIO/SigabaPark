import Definitions.Def_Foundations_IBESelectiveAdvantage

open Foundations Foundations.IBESelectiveAdvantage
open IBESelectiveReplay IBESelectiveTableGame IBEReplayBound
variable {I U : Type} [DecidableEq I] [Fintype U] [Nonempty U] {q N : ℕ}

theorem solution (base : U → Base (Fin N)) (client : U → Client I ℚ)
    (out : U × T q N → ℚ) (log : U × T q N → List (Action q)) (j : U × T q N → Fin q)
    (hq : 0<q) (hn : 0<N) (run : ∀ u,real (base u.1) u.2 (client u.1) {}=some (out u,log u))
    (challenge : ∀ u,Action.challenge (j u) ∈ log u) (bounded : ∀ u,|out u|≤1) :
    |mean out| ≤ q*|guessed (q:=q) base client| + (q.choose 2 : ℚ)/N := by
  apply IBESelectiveAdvantage.advantage <;> assumption
