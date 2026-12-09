import Definitions.Def_Foundations_IDRuntimeCost

open Foundations
open SigabaNeo MerkleBounds IDRawWrapper IDHostCircuit
open Foundations.IDRuntimeCost

/-- The exponent is fixed for the protocol's channel counts. Costs include the initializer, the original adversary, and every pre- and postprocessor. -/
theorem Foundations.IDRuntimeCost.public_boot_cost (n m : ℕ) : ∃ K d : ℕ,∀ i : Job n m,
    (IDRuntimeWrapper.machine i.c i.M i.N i.op i.A).cost≤K*(size i+1)^d := by
  sorry
