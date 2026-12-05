import Definitions.Def_Foundations_EncodedPRFPadGame

open Foundations Foundations.EncodedPRF Foundations.EncodedPRFPadGame Foundations.EncodedPRFForward SigabaNeo Cslib

theorem solution (n L l : ℕ) (hn : 0 < n) {Y : Type} [Fintype Y] [Nonempty Y]
    (reply : Y → Relay.WordLe l) (A : Machine 1) (x : W) (F : PMF (Blocks n L → Y)) :
    let P := checked n L
    let R := reduction P A (n*L+n) l
    R.cost ≤ factor P A.time (n*L+n) l * A.cost ∧
    EncodedPRFExperiment.experiment (parse n L) reply R x F =
      EncodedPRFExperiment.experiment (read (n*L)) reply A x (F.map fun g => g ∘ padded (L := L) hn) ∧
    EncodedPRFExperiment.experiment (parse n L) reply R x (Probability.PMF.uniformOfFintype (Blocks n L → Y)) =
      EncodedPRFExperiment.experiment (read (n*L)) reply A x
        (Probability.PMF.uniformOfFintype (Relay.WordLe (n*L) → Y)) := by
  obtain ⟨hl,hc⟩ := checked_shape n L
  have he := checked_law n L A.time hn
  have hb (q : W) (_ : q.length ≤ A.time) := req_len n L hn q
  exact ⟨cost_le _ _ _ _ hl hc,
    EncodedPRFExperiment.real _ _ _ _ _ _ _ _ reply hl hc he hb (comm n L hn) x F,
    EncodedPRFExperiment.ideal _ _ _ _ _ _ _ _ reply hl hc he hb (comm n L hn) x⟩
