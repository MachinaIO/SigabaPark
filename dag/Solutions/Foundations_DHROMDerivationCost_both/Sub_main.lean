import Definitions.Def_Foundations_DHROMDerivationCost

open Foundations SigabaNeo Cslib ROM DHROMDerivationMachine DHROMDerivationCost

/-- Uniform cost of static and forward-secure ROM derivation machines. The fixed polynomial covers arithmetic, every framing and register operation, the final oracle submission and both machine descriptions. -/
theorem solution : ∃ K d : ℕ,∀ x : Input,
    (staticCall x.h x.P x.p x.t x.B).cost+(forwardCall x.h x.P x.p x.t x.B).cost≤K*(size x+1)^d := by
  exact DHROMDerivationCost.uniform 
