import Definitions.Def_Foundations_SchnorrID_SimNExists

open SigabaNeo Foundations Cslib Turing

theorem solution :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → ∀ A : Machine 3,
        ∃ (k n : ℕ) (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ),
          (Machine.ofPTM N T).cost ≤ K * A.cost * (P.width + ℓ + 1) ^ e ∧
          ∀ α, α < P.q → SchnorrID.SimSpec P p impl ℓ A α N stop T := by
  obtain ⟨K, e, h⟩ := Foundations.SchnorrID.SimN.machSim_exists'
  refine ⟨K, e, fun P p ℓ t impl _ _ hl A => ?_⟩
  obtain ⟨k, S, _, N, stop, T, hc, hs⟩ := h P p ℓ A
  let eq := Fintype.equivFin S
  refine ⟨k, Fintype.card S, SchnorrID.renPTM N eq, fun q => stop (eq.symm q), T, ?_,
    fun α _ => ?_⟩
  · rw [SchnorrID.cost_ofPTM_ren]; exact hc
  · obtain ⟨hm⟩ := hs α
    exact SchnorrID.simSpec_of_machSim hl A α _ _ T (hm.ren eq)
