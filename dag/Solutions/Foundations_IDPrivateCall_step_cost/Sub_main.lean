import Definitions.Def_Foundations_IDPrivateCall

open Foundations
open SigabaNeo Cslib IDHostCircuit ShamirRoot IDPrivateBank IDPrivateTransition MerkleBounds
open Foundations.IDPrivateCall

/-- The snapshot preserves the original request and bank while the native verifier runs. The install phase consumes a single sample from that run. -/
theorem solution (op : Bool) : ∃ K d : ℕ,∀ (i : Arg) (M : Machine),(build op i M).M.cost≤K*(size i+M.cost+1)^d := by
  exact Foundations.IDPrivateCall.uniform op
