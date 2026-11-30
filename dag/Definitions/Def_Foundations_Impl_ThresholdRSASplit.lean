import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
/-!
Boneh–Shoup Exercise 22.9(a). Combining the powers for the integer shares r and r minus d recovers the RSA inverse power on every unit.
-/

namespace Foundations.ThresholdRSASplit

/-- Partial RSA inversion on a unit; the second exponent can be negative. -/
def partialPower {n : ℕ} (c : (ZMod n)ˣ) (d : ℤ) := c ^ d

/-- Combine the two partial inversions by division. -/
def combine {n : ℕ} (u v : (ZMod n)ˣ) := u / v

/-- Acceptance probability on the second share r-d for r uniform on [1,n²]. -/
noncomputable def testShare (n d : ℕ) (test : ℤ → ℝ) : ℝ :=
  (∑ r ∈ Finset.range (n^2), test ((r:ℤ) + 1 - d)) / n^2

end Foundations.ThresholdRSASplit
