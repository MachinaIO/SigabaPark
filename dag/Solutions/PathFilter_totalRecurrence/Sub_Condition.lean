import Definitions.Def_PathFilter

open PathFilter

private theorem scale (n : Nat) (f : List Bool → Nat) (k : Nat) :
    sumMasks n (fun es => k * f es) = k * sumMasks n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumMasks]
    rw [ih (fun es => f (false :: es)), ih (fun es => f (true :: es)), Nat.mul_add]

theorem solution (n : Nat) :
    PathFilter.sumMasks (n + 2) PathFilter.weight =
      PathFilter.sumMasks (n + 1) PathFilter.weight + 4 * PathFilter.sumMasks n PathFilter.weight := by
  change sumMasks (n + 1) weight + (sumMasks n (fun es => 2 * weight es) +
    sumMasks n (fun es => 2 * weight es)) = _
  rw [scale]
  omega
