import Definitions.Def_Foundations_EncodedPRFPadTape

open Foundations Foundations.EncodedPRF Foundations.EncodedPRFPadTape SigabaNeo

theorem Foundations.EncodedPRFPadTape.encoding_cost (n L : ℕ) (hn : 0 < n) :
    (machine n L).cost ≤ (GGMHM.KM + 6 * 3^42 * 65 * 241) *
      (n*L + (n*L+1)*(n+5) + 3)^2 ∧
    ∀ w : Relay.WordLe (n*L), (machine n L).run w.val =
      PMF.pure (flatten (padded (L := L) hn w)) := by
  sorry
