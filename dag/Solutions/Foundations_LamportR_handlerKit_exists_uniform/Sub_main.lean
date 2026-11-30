import Definitions.Def_Foundations_LamportTapeHandler

open SigabaNeo Foundations

theorem solution (p : Lamport.Params) :
    let X := p.secBits + p.msgLen + p.len + 1
    ∃ H : LamportR.HandlerKit p, H.m = 39 ∧
      H.q₀ ≤ 244255000 * X ^ 4 ∧ H.q₁ ≤ 22000 * X ^ 2 ∧
      ∀ o, (H.H o).states ≤ 660000 * X ^ 2 := by
  exact ⟨LamportTapeHandler.kit p, rfl, LamportTapeHandler.uniform_bounds p⟩
