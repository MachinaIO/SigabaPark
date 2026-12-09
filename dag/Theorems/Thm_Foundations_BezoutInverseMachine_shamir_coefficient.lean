import Definitions.Def_Foundations_BezoutInverseMachine

open Foundations.BezoutInverseMachine SigabaNeo.Lattices.Algo

theorem Foundations.BezoutInverseMachine.shamir_coefficient (W : ℕ) :
    (machine W).Deterministic ∧ (machine W).cost ≤ bound W ∧
    ∀ f e : ℕ, f < 2^W → e < 2^W → 1 < e → f.Coprime e →
      ∃ t q : ℕ, t < 2^W ∧ q < 2^(2*W) ∧
        (machine W).run (toBits W f ++ toBits W e) = PMF.pure (toBits W t) ∧
        f*t = 1 + e*q ∧
        ∀ (G : Type) [CommGroup G] (w y : G), w^e = y^f → (w^t / y^q)^e = y := by
  sorry
