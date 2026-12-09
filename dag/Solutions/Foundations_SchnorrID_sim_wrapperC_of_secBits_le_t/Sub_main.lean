import Theorems.Thm_Foundations_SchnorrID_sim_wrapperL

open SigabaNeo Foundations

/-- The sampling width covers the unary security prefix in the input of the simulator. -/
theorem solution :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), p.secBits ≤ t → P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → SchnorrID.SimWrapper P p ℓ t impl K e := by
  obtain ⟨K, e, h⟩ := SchnorrID.sim_wrapperL
  refine ⟨K * 2 ^ e, e, ?_⟩
  intro P p ℓ t impl hlen hv hc hl A
  obtain ⟨B, hB, hw⟩ := h P p ℓ t impl hv hc hl A
  refine ⟨B, hB.trans ?_, hw⟩
  let x := P.width + ℓ + t + 1
  have hb : P.width + ℓ + t + p.secBits + 1 ≤ 2 * x := by dsimp [x]; omega
  calc
    _ ≤ K * A.cost * (2 * x) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb e)
    _ = K * 2 ^ e * A.cost * x ^ e := by rw [mul_pow]; ring
