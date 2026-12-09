import Definitions.Def_Foundations_IBESelectiveTableGame

open Foundations Foundations.IBESelectiveTableGame
open IBESelectiveReplay IBEReplayLegality IBEReplayBound IBEIdentityCollisions
variable {I U : Type} [DecidableEq I] [Fintype U] [Nonempty U] {q N : ℕ}

theorem solution (base : U → Base (Fin N)) (client : U → Client I ℚ)
    (out : U × T q N → ℚ) (log : U × T q N → List (Action q)) (j : U × T q N → Fin q)
    (hn : 0<N) (run : ∀ u,real (base u.1) u.2 (client u.1) {}=some (out u,log u))
    (challenge : ∀ u, Action.challenge (j u) ∈ log u) (bounded : ∀ u, |out u|≤1) :
    |mean out - mean (fun u : U × T q N =>
      ∑ g : Fin q,score (selective (base u.1) u.2 g (client u.1) {}))| ≤ (q.choose 2 : ℚ)/N := by
  apply IBESelectiveTableGame.birthday_gap <;> assumption
