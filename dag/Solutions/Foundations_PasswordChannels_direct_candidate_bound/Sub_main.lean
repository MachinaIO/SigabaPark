import Definitions.Def_Foundations_PasswordChannels

open Foundations SigabaNeo

theorem solution
    (p : ID.Params) (n : ℕ) (digest : List Bool → List Bool) (I : Impl ID.sig)
    (h : PasswordChannels.Laws p n digest I) :
    ID.Correct p I ∧ ∀ A : Machine 3,
      prob (ID.exp p I ID.Attack.direct A) (fun r => r.2.won = true) ≤
        (PasswordChannels.guessLaw p n digest A true).toReal := by
  exact ⟨PasswordChannels.correct h, PasswordChannels.secure_law h⟩
