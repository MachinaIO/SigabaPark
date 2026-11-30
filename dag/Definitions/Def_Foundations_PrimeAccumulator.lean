import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Basic

/-!
# Prime-product accumulator (Boneh–Shoup §10.9, pp. 421–422)

The group abstracts the units modulo an RSA modulus. A membership witness
contains one group element. A nonmembership witness contains a group element
and a signed Bézout coefficient. The two verification equations also make
sense for arbitrary commitments.
-/

namespace Foundations.PrimeAccumulator

variable {X G : Type} [CommGroup G]

def commit (g : G) (H : X → ℕ) (s : Finset X) : G :=
  g ^ (∏ x ∈ s, H x)

def nonmember (g : G) (H : X → ℕ) (s : Finset X) (x : X) : G × ℤ :=
  let e := ∏ z ∈ s, H z
  (g ^ Nat.gcdA (H x) e, Nat.gcdB (H x) e)

end Foundations.PrimeAccumulator
