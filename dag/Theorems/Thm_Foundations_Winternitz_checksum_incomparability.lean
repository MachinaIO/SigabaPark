import Definitions.Def_Foundations_Winternitz_Encoding

open Foundations.Winternitz

theorem Foundations.Winternitz.checksum_incomparability :
    ∀ (v d : ℕ), 1 ≤ d → DominationFree v (encode d (bookN0 v d) (bookN1 v d)) := by
  sorry
