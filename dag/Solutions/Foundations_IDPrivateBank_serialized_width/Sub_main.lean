import Definitions.Def_Foundations_IDPrivateBank

open Foundations
open SigabaNeo Cslib IDHostCircuit MerkleBounds
open Foundations.IDPrivateBank

/-- The unused, live and retired encodings distinguish an empty private state from a vacant slot. A table update preserves every other slot. -/
theorem solution (l : List W) (N : ℕ)
    (h : ∀ w∈l,w=[] ∨ w=retired ∨ ∃ s : W,s.length≤N ∧ w=live s) :
    (encodeTuple l).length≤l.length*(2*(2*N+4)+1) := by
  exact Foundations.IDPrivateBank.width l N h
