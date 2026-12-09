import Definitions.Def_Foundations_ProximityMaskBias

open Foundations.ProximityComparison Cslib Probability.PMF

theorem solution (p width t : ℕ) [Fact p.Prime]
    (a b b' : Fin t → ZMod p) (h : ∀ i, a i = b i ↔ a i = b' i) :
    dist ((Mask.rounds p width t).map (fun c i => server (a i) (b i) (c i)))
      (uniformOfFintype (Fin t → Coins p)) ≤ t*Mask.error p width ∧
    dist ((Mask.rounds p width t).map fun c i => alice (a i) (b i) (c i))
      ((Mask.rounds p width t).map fun c i => alice (a i) (b' i) (c i)) ≤ 2*(t*Mask.error p width) := by
  exact ⟨Mask.server_distance ..,Mask.alice_distance _ _ _ _ _ _ h⟩
