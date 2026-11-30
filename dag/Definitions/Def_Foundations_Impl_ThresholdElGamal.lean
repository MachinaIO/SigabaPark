import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
/-!
Boneh–Shoup §22.3.2. Interpolation in the exponent reconstructs the ElGamal shared group element for every subset of distinct evaluation nodes larger than the polynomial degree.
-/

namespace Foundations.ThresholdElGamal

/-- The local decryption share at server j. -/
def share {G : Type} [CommGroup G] {q : ℕ} (v : G) (f : Polynomial (ZMod q))
    (x : ℕ → ZMod q) (j : ℕ) : G := v ^ (f.eval (x j)).val

/-- The combiner multiplies the supplied group elements raised to the public
Lagrange coefficients at zero. -/
noncomputable def combine {G : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]
    (J : Finset ℕ) (x : ℕ → ZMod q) (w : ℕ → G) : G :=
  ∏ j ∈ J, w j ^ ((Lagrange.basis J x j).eval 0).val

end Foundations.ThresholdElGamal
