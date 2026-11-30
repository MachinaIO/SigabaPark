import Definitions.Def_Foundations_RevocationTree

open Foundations.RevocationTree

theorem Foundations.RevocationTree.cover_keys (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) :
    ((cover h f).filter (fun p => decide (p <+: path h x))).length =
      if f x then 0 else 1 := by
  sorry
