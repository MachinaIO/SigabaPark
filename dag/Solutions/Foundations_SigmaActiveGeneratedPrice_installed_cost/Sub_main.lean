import Definitions.Def_Foundations_SigmaActiveGeneratedPrice

open Classical
open Foundations
open SigabaNeo Cslib SigmaProtocol IDBudgetPoly
open Foundations.SigmaActiveGeneratedPrice

/-- The polynomial separately charges both installed prover ports, their storage and reply budgets, the five-channel adversary and the underlying algorithms. -/
theorem solution : ∃ K d : ℕ,∀ i : Input,(alg i).cost≤K*(size i+1)^d := by
  exact Foundations.SigmaActiveGeneratedPrice.uniform 
