import Definitions.Def_Foundations_BallotTallyRange

open Foundations

open Foundations.BallotTallyRange

theorem solution {G : Type} [AddCommGroup G] {q n : ℕ} (g : G) (ord : addOrderOf g=q) (pos : 0<q) (large : q≤n) :
    ¬ ∃ d : G → Option ℕ, ∀ k≤n, d (k • g)=some k := by
  classical
  exact BallotTallyRange.necessary g ord pos large
