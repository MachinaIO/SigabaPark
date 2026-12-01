import Definitions.Def_Foundations_FSMarkedTape

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem Foundations.FSMarkedTape.reduction_uniform : ∃ K : ℕ, ∀ {σ : Type} {ops : ℕ} (j : ℕ) (A : Machine ops)
    (O : Fin ops × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ),
    (FSMarkedTape.machine j A).cost ≤ K*(j+2)^2*A.cost ∧
    (FSMarkedTape.machine j A).runWith O x s=A.runWith O x s := by sorry
