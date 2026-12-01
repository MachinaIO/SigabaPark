import Definitions.Def_Foundations_GQGeneratedKeyOW

open Foundations
open SigabaNeo Cslib GQTape GQIDImpl NumberKit
open scoped ENNReal
open Foundations.GQGeneratedKeyOW

/-- Boneh–Shoup, Example 19.5. A machine given the generated public key must return any valid encoded witness. The same machine inverts an ordinary uniform RSA challenge, up to the bounded sampling error of the honest generator. -/
theorem solution (p : ID.Params) (k h l r e s : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r)) (he : e<2^(k+1))
    (cop : (Nat.card (U (l*r))).Coprime e) (A : Machine) :
    generated p (impl p k h (l*r) e s) (k+1) (l*r) e A true ≤
      (Probability.PMF.uniformOfFintype (U (l*r))).bind (invert (k+1) (l*r) e A) true+
        ENNReal.ofReal ((1/2:ℝ)^s) := by
  exact bound p k h l r e s hl hr apart hw tight he cop A
