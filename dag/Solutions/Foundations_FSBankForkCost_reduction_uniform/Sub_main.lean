import Definitions.Def_Foundations_FSBankForkCost

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP FSBankFork MerkleBounds
open Foundations.FSBankForkCost

theorem solution  : ∃ C d : ℕ,∀ (sim guest : Machine) (n t ℓ : ℕ),
    (FSBankFork.machine sim guest n t ℓ).cost≤C*(sim.cost+guest.cost+n+t+ℓ+1)^d := by
  apply FSBankForkCost.uniform <;> assumption
