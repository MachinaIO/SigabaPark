import Definitions.Def_Foundations_SigncryptionGatedAECost

open Foundations SigncryptionGatedAECost
open SigabaNeo Cslib ROM MerkleBounds SigncryptionAEPortCost
open SigncryptionGateMachine SigncryptionGateCost
open Foundations.SigncryptionGatedAECost

/-- The polynomial for the protected AE adversary charges both compiled wrappers, initial data and descriptions of all local programs. -/
theorem solution (n k : ℕ) : ∃ K d : ℕ,∀ (a : Args n k) (always select : Fin n → Bool),
    (wrap a always select).cost≤K*(width a+1)^d := by
  exact SigncryptionGatedAECost.uniform n k
