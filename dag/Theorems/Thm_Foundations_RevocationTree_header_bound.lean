import Definitions.Def_Foundations_RevocationTree

open Foundations.RevocationTree

theorem Foundations.RevocationTree.header_bound (h : ℕ) (f : Leaf h → Bool)
    (hr : 0 < revoked h f) :
    ((cover h f).length : ℝ) ≤ revoked h f * Real.logb 2 (2 ^ h / (revoked h f : ℝ)) := by
  sorry
