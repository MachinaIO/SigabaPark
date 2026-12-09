import Definitions.Def_Foundations_EncryptThenSignSenderCost

open Foundations Foundations.EncryptThenSignSenderCost SigabaNeo Foundations.SignatureReducerCost

theorem Foundations.EncryptThenSignSenderCost.cross_recipient_cost : ∃ C e : ℕ, ∀ (g : EncryptThenSignChannel.Config) (A : Machine 1) (R : ℕ),
    (EncryptThenSignSenderGame.reducer g A R).cost ≤ C*(protectedSize ⟨g,A,R⟩+1)^e := by
  sorry
