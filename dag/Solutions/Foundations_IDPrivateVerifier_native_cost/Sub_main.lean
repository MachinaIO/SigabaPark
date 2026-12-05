import Definitions.Def_Foundations_IDPrivateVerifier

open Foundations
open SigabaNeo Cslib IDHostCircuit MerkleBounds
open Foundations.IDPrivateVerifier

/-- One execution of the first verifier supplies both the public challenge and the private register. The second verifier consumes the same register verbatim. Malformed native output uses the identification interface's decoding rule. -/
theorem solution : ∃ K d : ℕ,∀ M : Machine,(start M).cost+(finish M).cost≤K*(M.cost+1)^d := by
  exact Foundations.IDPrivateVerifier.uniform
