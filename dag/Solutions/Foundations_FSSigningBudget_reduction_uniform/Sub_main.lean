import Definitions.Def_Foundations_FSSigningBudget

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP FSSimPacket FSSigningBank MerkleBounds
open Foundations.FSSigningBudget

theorem solution  : ∃ C d : ℕ,∀ (M : Machine) (n ℓ t : ℕ),
    (bankM (sampler M n ℓ) n t).cost≤C*(M.cost+n+ℓ+t+1)^d := by
  apply FSSigningBudget.uniform <;> assumption
