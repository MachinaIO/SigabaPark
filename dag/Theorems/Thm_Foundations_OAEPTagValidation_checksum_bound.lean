import Definitions.Def_Foundations_OAEPTagValidation

namespace Foundations.OAEPTagValidation
open Cslib Probability FOFalsePositive FOCheckedImage
open scoped ENNReal
variable {X : Type} [Fintype X] [DecidableEq X]

theorem checksum_bound {α : Type} (n : ℕ)
    (P : OracleComp (Resp (M:=X) (C:=Claim X n) (Tag n)) α)
    (Q : ℕ) (budget : P.IsCostBounded cost Q) (cache : Cache X (Tag n)) :
    CloseTo (checked (coins n) commit key none P cache)
      (((OracleComp.interpret (lazy (coins n) commit key none) P).run cache).map Prod.fst)
      (Q*((2:ℝ≥0∞)^n)⁻¹) := by
  sorry

end Foundations.OAEPTagValidation
