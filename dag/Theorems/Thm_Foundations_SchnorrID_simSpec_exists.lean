import Definitions.Def_Foundations_SchnorrID_SimSpec

open SigabaNeo Foundations Cslib Turing

theorem Foundations.SchnorrID.simSpec_exists :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → ∀ A : Machine 3,
        ∃ (k n : ℕ) (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ),
          (Machine.ofPTM N T).cost ≤ K * A.cost * (P.width + ℓ + 1) ^ e ∧
          ∀ α, α < P.q → SchnorrID.SimSpec P p impl ℓ A α N stop T := by
  sorry
