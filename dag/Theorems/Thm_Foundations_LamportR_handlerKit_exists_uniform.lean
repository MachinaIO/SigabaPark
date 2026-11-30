import Definitions.Def_Foundations_Lamport_Reduction

open SigabaNeo Foundations

/-- The coefficients and degrees of the handler bounds are independent of all parameters. -/
theorem Foundations.LamportR.handlerKit_exists_uniform (p : Lamport.Params) :
    let X := p.secBits + p.msgLen + p.len + 1
    ∃ H : LamportR.HandlerKit p, H.m = 39 ∧
      H.q₀ ≤ 244255000 * X ^ 4 ∧ H.q₁ ≤ 22000 * X ^ 2 ∧
      ∀ o, (H.H o).states ≤ 660000 * X ^ 2 := by
  sorry
