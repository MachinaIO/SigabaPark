import Definitions.Def_Foundations_SchnorrID_ClosedSim

open SigabaNeo Foundations Cslib Turing

theorem Foundations.SchnorrID.closedSim_exists :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → ∀ A : Machine 3,
        ∃ (k n : ℕ) (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ),
          (Machine.ofPTM N T).cost ≤ K * A.cost * (P.width + ℓ + 1) ^ e ∧
          ∀ α, α < P.q →
            SchnorrID.ClosedSim
              (RewindKit.recO (SchnorrID.orec p impl (SchnorrID.vkOf P α) (Schnorr.sc P α))
                SchnorrID.stopQ)
              (SchnorrID.progOf p A (SchnorrID.vkOf P α)) (({}, none), none) N stop T
              (N.initialConfig (P.elt α)) := by
  sorry
