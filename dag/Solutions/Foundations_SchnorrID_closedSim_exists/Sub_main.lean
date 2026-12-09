import Theorems.Thm_Foundations_SchnorrID_simSpec_exists

open SigabaNeo Foundations Cslib Turing

theorem solution :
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
  obtain ⟨K, e, h⟩ := Foundations.SchnorrID.simSpec_exists
  refine ⟨K, e, fun P p ℓ t impl hv hcq hl A => ?_⟩
  obtain ⟨k, n, N, stop, T, hc, hs⟩ := h P p ℓ t impl hv hcq hl A
  exact ⟨k, n, N, stop, T, hc, fun α hα =>
    SchnorrID.closedSim_of_simSpec hl A α N stop T (hs α hα)⟩
