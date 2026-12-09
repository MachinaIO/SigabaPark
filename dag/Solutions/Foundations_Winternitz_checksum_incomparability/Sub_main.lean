import Definitions.Def_Foundations_Winternitz_Encoding

open Foundations.Winternitz

theorem solution :
    ∀ (v d : ℕ), 1 ≤ d → DominationFree v (encode d (bookN0 v d) (bookN1 v d)) := by
  exact fun _ _ hd => dominationFree_book hd
