import Definitions.Def_Foundations_SignatureReducerCost

open Foundations Foundations.SignatureReducerCost SigabaNeo

theorem solution : ∃ C e : ℕ, ∀ (g : EncryptThenSignChannel.Config) (A : Machine 1) (R : ℕ),
    (EncryptThenSignProtected.reducer g A R).cost ≤ C*(protectedSize ⟨g,A,R⟩+1)^e := by
  exact Foundations.SignatureReducerCost.protectedCost
