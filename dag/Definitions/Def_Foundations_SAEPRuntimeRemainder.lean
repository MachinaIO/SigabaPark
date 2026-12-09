import Definitions.Def_Foundations_CurveRemainder
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! Restoring division on the Euclidean decoder's runtime input words.
The same clocked tape program supports quotient and remainder projection
by selecting the corresponding final register. -/
namespace Foundations.SAEPRuntimeRemainder
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF.MRProg RSATDF.InvModP NumberKit ShamirQuotient

theorem uniform : ∃ C d : ℕ,∀ W : ℕ,(CurveRemainder.remainder W).cost+(ShamirQuotient.machine W).cost ≤ C*(W+1)^d := by
  let z := fun W : ℕ => W
  have w : MerkleBounds.Poly z (fun i => i) := MerkleBounds.linear (by intro i;simp [z])
  have b : MerkleBounds.Poly z ShamirQuotient.bound := by
    unfold ShamirQuotient.bound ShamirQuotient.width ShamirQuotient.states ShamirQuotient.count
    with_reducible repeat' first | exact w | apply MerkleBounds.const | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow
  exact (b.add b).of_le (fun W => Nat.add_le_add (CurveRemainder.cost W) (ShamirQuotient.cost W))
end Foundations.SAEPRuntimeRemainder
