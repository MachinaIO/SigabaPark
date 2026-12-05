import Definitions.Def_Foundations_ChecksumSupport

open Foundations.ChecksumSupport

theorem Foundations.ChecksumSupport.containment_free {v : ℕ} (a b : Finset (Fin v))
    (hab : a ≠ b) : ¬ encode a ⊆ encode b := by
  sorry
