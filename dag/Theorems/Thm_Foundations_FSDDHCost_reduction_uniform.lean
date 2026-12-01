import Definitions.Def_Foundations_FSDDHCost

open Foundations
open SigabaNeo Cslib MerkleBounds GQTape GQCost FSDDHMachine RSAHashStages RSAHashWires
open Foundations.FSDDHCost

theorem Foundations.FSDDHCost.reduction_uniform  : ∃ K d : ℕ,∀ i : Input, (driver i.P i.z i.b i.M i.D).M.cost ≤ K*(size i+1)^d := by sorry
