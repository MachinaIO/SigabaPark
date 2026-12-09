import Definitions.Def_Foundations_DistinctDigest

open Foundations Foundations.DistinctDigest Cslib.Probability.PMF

theorem Foundations.DistinctDigest.birthday_probability {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (H : α → β) (hM : 100*Fintype.card β ≤ Fintype.card α) :
    (1/2 : ℝ) ≤ prob (iid (uniformOfFintype α) (samples (Fintype.card β))) (collision H) := by
  sorry
