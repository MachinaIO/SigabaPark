import Definitions.Def_Foundations_Pairing
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Scalar formulas for the pairing-based signatures and selective IBE

Boneh–Shoup v0.6, pp. 639–643 and 651–653. All values in these formulas are
exponents relative to the fixed generators. A group element's exponent is
used to describe its value, and need not be known to the algorithm.
The scalar field has the order of the source group in the pairing assumption.
The list of polynomial coefficients is in ascending degree.
-/

namespace Foundations.BonehBoyen

abbrev Scalar (P : Pairing.Params) := ZMod P.q

def evalPoly {R : Type} [CommRing R] (x : R) : List R → R
  | [] => 0
  | c :: cs => c + x * evalPoly x cs

/-- Evaluation of the quotient of f(X)-f(m) by X-m. The formula also
covers evaluation at the root and never divides in the field. -/
def quotientEval {R : Type} [CommRing R] (a m : R) : List R → R
  | [] => 0
  | _ :: cs => evalPoly m cs + a * quotientEval a m cs

/-- Synthetic division in ascending coefficient order. The first output is f(m).
For a nonempty input of length n the second output has exactly n-1 entries. -/
def divideAt {R : Type} [CommRing R] (m : R) : List R → R × List R
  | [] => (0,[])
  | [c] => (c,[])
  | c :: k :: cs =>
    let (v,l) := divideAt m (k :: cs)
    (c+m*v,v :: l)

/-- Pair public coefficients with the supplied group elements and add the
scalar multiples. The evaluator only reads the published powers. -/
def combine {F G : Type} [Zero G] [Add G] [SMul F G] : List F → List G → G
  | c :: cs, x :: xs => c • x + combine cs xs
  | _, _ => 0

/-- The polynomial tail after removing the leading term from the quotient
of X^(d+2)-m^(d+2) by X-m. Its degree in a is at most d. -/
def powerTail {R : Type} [CommRing R] (a m : R) : ℕ → R
  | 0 => m
  | d+1 => m * (a^(d+1) + powerTail a m d)

/-- Section 15.5.4, including the special rule for the master scalar. -/
def sgSign {F : Type} [Field F] [DecidableEq F] (a b m r : F) : F × F :=
  if a = m then (b,0) else (r,(b-r)/(a-m))

/-- Section 15.5.4.1, on an admissible signing nonce. -/
def bbSign {F : Type} [Field F] (a b h m r : F) := h / (a+r*b+m)

/-- Exponents of the two key elements for the identity j. -/
def ibeKey {R : Type} [CommRing R] (a b w j t : R) : R × R :=
  (w + (a*j+b)*t,t)

/-- Exponents of the two key elements computed by (15.31), using the
DBDH input and the simulator's chosen scalars. -/
def puncturedKey {F : Type} [Field F] (a b κ target j t : F) : F × F :=
  (-(b*κ)/(j-target) + (a*(j-target)+κ)*t, t-b/(j-target))

end Foundations.BonehBoyen
