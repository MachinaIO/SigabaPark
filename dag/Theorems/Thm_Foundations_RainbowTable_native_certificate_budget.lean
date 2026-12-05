import Definitions.Def_Foundations_RainbowTableVerificationBudget

open Foundations SigabaNeo RainbowTable RainbowTableEndpointCosts RainbowTableVerificationBudget PasswordChallenge

theorem Foundations.RainbowTable.native_certificate_budget
    (p : ID.Params) (n m : ℕ) (hash : Machine) (rows : List (RainbowTable.Word × RainbowTable.Word)) (qs : List RainbowTable.Word)
    (width : ∀ r ∈ rows, r.1.length=n ∧ r.2.length=n) :
    let V := verifier p n m hash
    (serialize rows).length + V.descLen + total rows qs * V.time ≤
      rows.length*(2*n) + (qs.length*rows.length+1)*(wrapperBound p n m*hash.cost) := by
  sorry
