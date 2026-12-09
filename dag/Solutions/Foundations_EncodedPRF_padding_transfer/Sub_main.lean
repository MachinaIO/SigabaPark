import Definitions.Def_Foundations_EncodedPRF

open Foundations Foundations.EncodedPRF Cslib

theorem solution (n L : ℕ) (hn : 0 < n) {Y : Type} [Fintype Y] [Nonempty Y]
    (F : PMF (Blocks n L → Y)) (D : PMF (Tree (Relay.WordLe (n*L)) Y)) :
    let e := padded (L := L) hn
    experiment (D.map (forward e)) F = experiment D (F.map fun g => g ∘ e) ∧
    experiment (D.map (forward e)) (Probability.PMF.uniformOfFintype (Blocks n L → Y)) =
      experiment D (Probability.PMF.uniformOfFintype (Relay.WordLe (n*L) → Y)) ∧
    ∀ (a : Tree (Relay.WordLe (n*L)) Y) (g : Blocks n L → Y),
      (transcript g (forward e a)).2.length = (transcript (g ∘ e) a).2.length := by
  exact ⟨forward_real _ F D, forward_ideal _ D, fun a g => by simp [forward_trace]⟩
