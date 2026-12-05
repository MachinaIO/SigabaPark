import Definitions.Def_Foundations_OPRFOneMoreCacheCapacity

open Foundations Foundations.OPRFOneMoreCacheCapacity
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreOutputTape
open OPRFOneMoreCacheTapes FSCacheTape Cascade.RedLookup MerkleBounds
variable {G Y : Type} [DecidableEq G]

theorem solution : ∃ K d : ℕ,∀ T ell,ell≤T → work T ell≤K*(T+1)^d := by
  exact Foundations.OPRFOneMoreCacheCapacity.cost
