import Definitions.Def_Foundations_GeneralLamportBound

open Foundations.GeneralLamport

theorem solution :
    ∀ {M X Y K R : Type} {n : ℕ} [DecidableEq M] [DecidableEq Y] [Nontrivial M]
      [Fintype X] [Fintype K] [Fintype R] [Nonempty X] [Nonempty K] [Nonempty R] [NeZero n],
    ∀ (P : M → Finset (Fin n)), Free P → ∀ (f : X → Y) (F : K → Fin n → X) (A : R → Attacker P X Y),
      keyed P f F A ≤ n * owAdv P f A + prfAdv P f F A := by
  intros;apply advantage <;> assumption
