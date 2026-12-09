import Definitions.Def_Foundations_ProximityComparison

open Cslib Foundations.ProximityComparison

theorem solution (p t : ℕ) [Fact p.Prime] (a b b' : Fin t → ZMod p)
    (h : ∀ i, a i = b i ↔ a i = b' i) :
    ((Probability.PMF.uniformOfFintype (Fin t → Coins p)).map
      (fun c i => server (a i) (b i) (c i)) = Probability.PMF.uniformOfFintype (Fin t → Coins p)) ∧
    ((Probability.PMF.uniformOfFintype (Fin t → Coins p)).map (fun c i => alice (a i) (b i) (c i)) =
      (Probability.PMF.uniformOfFintype (Fin t → Coins p)).map (fun c i => alice (a i) (b' i) (c i))) ∧
    (∀ x : ZMod p, (U p).map (decoded x x) = PMF.pure 0) ∧
    (∀ x y : ZMod p, x ≠ y → (((U p).map (decoded x y)) 0).toReal = (p : ℝ)⁻¹) := by
  exact ⟨fresh_server ..,fresh_alice p t a b b' h,true_positive p,false_positive p⟩
