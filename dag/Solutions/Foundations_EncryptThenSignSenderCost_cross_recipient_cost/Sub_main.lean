import Definitions.Def_Foundations_EncryptThenSignSenderCost

open Foundations Foundations.EncryptThenSignSenderCost SigabaNeo Foundations.SignatureReducerCost

theorem solution : ∃ C e : ℕ, ∀ (g : EncryptThenSignChannel.Config) (A : Machine 1) (R : ℕ),
    (EncryptThenSignSenderGame.reducer g A R).cost ≤ C*(protectedSize ⟨g,A,R⟩+1)^e := by
  exact Foundations.EncryptThenSignSenderCost.uniform
