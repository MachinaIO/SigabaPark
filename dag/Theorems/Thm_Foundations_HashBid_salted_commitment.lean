import Definitions.Def_Foundations_HashBid

open Cslib Foundations Foundations.HashBid 

theorem Foundations.HashBid.salted_commitment {M R C : Type} (H : M × R → C) (coins : PMF R) (m : M) (a b : M × R) (c : C) : (∀ o, accepts H (commit H m o) (m,o)) ∧
    (coins.map (commit H m) = coins.map (fun o => H (m,o))) ∧
    (a.1 ≠ b.1 → accepts H c a → accepts H c b → a ≠ b ∧ H a = H b) := by sorry
