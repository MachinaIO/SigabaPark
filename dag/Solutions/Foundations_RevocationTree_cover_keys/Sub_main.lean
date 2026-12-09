import Definitions.Def_Foundations_RevocationTree

open Foundations.RevocationTree

theorem solution (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) :
    ((cover h f).filter (fun p => decide (p <+: path h x))).length =
      if f x then 0 else 1 := by
  induction h with
  | zero => cases x; cases hf : f () <;> simp [cover, path, hf]
  | succ h ih =>
    obtain ⟨b,x⟩ := x
    by_cases hz : revoked (h+1) f = 0
    · simp [cover, hz, clean _ f hz (b,x)]
    · cases b <;> simp [cover, hz, path, List.filter_append, List.filter_map,
        Function.comp_def, ih]
