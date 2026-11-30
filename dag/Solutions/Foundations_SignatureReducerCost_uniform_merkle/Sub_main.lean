import Definitions.Def_Foundations_SignatureReducerCost

open Foundations Foundations.SignatureReducerCost SigabaNeo

theorem solution : ∃ C e : ℕ, ∀ (A : Machine 1) (w d R : ℕ),
    (MerkleIndexedReduction.reducer A w d R).cost ≤ C*(A.cost+w+d+R+1)^e := by
  exact Foundations.SignatureReducerCost.merkle
