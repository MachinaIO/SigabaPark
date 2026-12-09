import Definitions.Def_Foundations_ElGamal_Fetch

open SigabaNeo Foundations

theorem solution : ∃ c : ℕ, Nonempty (ElGamalR.FetchKit c) :=
  Fetch.fetchKit_exists'
