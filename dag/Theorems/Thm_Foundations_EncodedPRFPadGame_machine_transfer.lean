import Definitions.Def_Foundations_EncodedPRFPadGame

open Foundations Foundations.EncodedPRF Foundations.EncodedPRFPadGame Foundations.EncodedPRFForward SigabaNeo Cslib

theorem Foundations.EncodedPRFPadGame.machine_transfer (n L l : ℕ) (hn : 0 < n) {Y : Type} [Fintype Y] [Nonempty Y]
    (reply : Y → Relay.WordLe l) (A : Machine 1) (x : W) (F : PMF (Blocks n L → Y)) :
    let P := checked n L
    let R := reduction P A (n*L+n) l
    R.cost ≤ factor P A.time (n*L+n) l * A.cost ∧
    EncodedPRFExperiment.experiment (parse n L) reply R x F =
      EncodedPRFExperiment.experiment (read (n*L)) reply A x (F.map fun g => g ∘ padded (L := L) hn) ∧
    EncodedPRFExperiment.experiment (parse n L) reply R x (Probability.PMF.uniformOfFintype (Blocks n L → Y)) =
      EncodedPRFExperiment.experiment (read (n*L)) reply A x
        (Probability.PMF.uniformOfFintype (Relay.WordLe (n*L) → Y)) := by
  sorry
