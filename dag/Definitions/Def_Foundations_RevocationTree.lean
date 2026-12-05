import Definitions.Def_Foundations_Game
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Complete binary subset-cover tree

Boneh–Shoup v0.6, §5.6, pp. 205–207. A leaf at height `h` is a sequence of
`h` binary choices. A revocation predicate marks excluded devices. A prefix
in the cover denotes a node whose key addresses every leaf below it. The root
prefix is empty. A clean subtree contributes one header block, a revoked leaf
contributes none, and a mixed subtree concatenates its two child covers.
-/

namespace Foundations.RevocationTree

def Leaf : ℕ → Type
  | 0 => Unit
  | h+1 => Bool × Leaf h

/-- Cardinality of the set of revoked leaves. -/
def revoked : (h : ℕ) → (Leaf h → Bool) → ℕ
  | 0, f => if f () then 1 else 0
  | h+1, f => revoked h (fun x => f (false, x)) + revoked h (fun x => f (true, x))

/-- Prefixes of the maximal clean subtrees. -/
def cover : (h : ℕ) → (Leaf h → Bool) → List (List Bool)
  | 0, f => if f () then [] else [[]]
  | h+1, f =>
    if revoked (h+1) f = 0 then [[]]
    else (cover h fun x => f (false, x)).map (false :: ·) ++
         (cover h fun x => f (true, x)).map (true :: ·)

/-- The root-to-device path, whose prefixes index keys held by the device. -/
def path : (h : ℕ) → Leaf h → List Bool
  | 0, _ => []
  | h+1, (b,x) => b :: path h x

theorem clean (h : ℕ) (f : Leaf h → Bool) (z : revoked h f = 0) (x : Leaf h) :
    f x = false := by
  induction h with
  | zero => cases x; simpa [revoked] using z
  | succ h ih =>
    obtain ⟨b,x⟩ := x
    obtain ⟨hl,hr⟩ := Nat.add_eq_zero_iff.mp z
    cases b
    · exact ih _ hl x
    · exact ih _ hr x

theorem matching_prefix_count (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) :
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

end Foundations.RevocationTree
