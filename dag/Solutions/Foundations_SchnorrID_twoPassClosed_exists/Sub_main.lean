import Theorems.Thm_Foundations_SchnorrID_closedSim_exists
import Theorems.Thm_Foundations_SchnorrID_extFinisher_exists

open SigabaNeo Foundations Cslib Turing

theorem solution :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → ∀ A : Machine 3,
        ∃ (k n : ℕ) (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ) (F : Machine),
          (Machine.ofPTM N T).cost * F.cost ≤ K * A.cost * (P.width + ℓ + 1) ^ e ∧
          ∀ α, α < P.q → ∀ w, SchnorrID.twoPassOutC P p impl A α (some w) ≤
            ((CoinLog.twoPassC N stop T (N.initialConfig (P.elt α))).bind fun cc =>
              F.run (encodeTuple [cc.1.tapes.output, cc.2.tapes.output])) w := by
  obtain ⟨K₁, e₁, h₁⟩ := Foundations.SchnorrID.closedSim_exists
  obtain ⟨K₂, e₂, h₂⟩ := Foundations.SchnorrID.extFinisher_exists
  refine ⟨K₁ * K₂, e₁ + e₂, fun P p ℓ t impl hv hcq hl A => ?_⟩
  obtain ⟨k, n, N, stop, T, hc, hs⟩ := h₁ P p ℓ t impl hv hcq hl A
  obtain ⟨F, hFc, hF⟩ := h₂ P ℓ hv hcq
  refine ⟨k, n, N, stop, T, F, ?_, fun α hα w =>
    SchnorrID.twoPassOutC_le_of_closedSim hl A α N stop T F (hs α hα) hF w⟩
  calc (Machine.ofPTM N T).cost * F.cost
      ≤ (K₁ * A.cost * (P.width + ℓ + 1) ^ e₁) * (K₂ * (P.width + ℓ + 1) ^ e₂) :=
        Nat.mul_le_mul hc hFc
    _ = K₁ * K₂ * A.cost * (P.width + ℓ + 1) ^ (e₁ + e₂) := by ring
