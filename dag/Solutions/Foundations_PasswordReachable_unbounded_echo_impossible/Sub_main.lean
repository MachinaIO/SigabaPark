import Definitions.Def_Foundations_PasswordReachable

open Foundations SigabaNeo

theorem solution (p : ID.Params) (n : ℕ) (digest : List Bool → List Bool) (I : Impl ID.sig) :
    ¬ PasswordChannels.Laws p n digest I := by
  exact PasswordReachable.impossible_old_laws p n digest I
