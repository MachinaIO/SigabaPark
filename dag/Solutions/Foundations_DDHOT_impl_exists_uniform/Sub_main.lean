import Definitions.Def_Foundations_Impl_DDHOT_Machine

open SigabaNeo Foundations Foundations.DDHOT

theorem solution : ∃ K d : ℕ, ∀ (P : DLog.ZpParams), P.Valid → ∀ secBits t : ℕ,
    ∃ I : Impl OT.sig, Laws P secBits t I ∧ OT.cost I ≤ K * (P.width + secBits + t + 1)^d := by
  exact ⟨4 * ElGamalM.ElG.KM, 4, fun P hv k t =>
    ⟨Tape.implementation P k t, Tape.laws_implementation P hv k t, Tape.cost_implementation P k t⟩⟩
