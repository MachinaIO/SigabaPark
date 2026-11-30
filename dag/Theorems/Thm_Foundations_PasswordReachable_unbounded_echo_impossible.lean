import Definitions.Def_Foundations_PasswordReachable

open Foundations SigabaNeo

theorem Foundations.PasswordReachable.unbounded_echo_impossible (p : ID.Params) (n : ℕ) (digest : List Bool → List Bool) (I : Impl ID.sig) :
    ¬ PasswordChannels.Laws p n digest I := by
  sorry
