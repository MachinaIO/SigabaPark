import Definitions.Def_RouterBlockAssumption
import Mathlib

theorem AdvancedEncryption.WE.RouterAudit.unit_ledger (B : SigabaNeo.Machine) :
    RouterBlockCandidate.singleBlock128.H () = 128 ∧
    (RouterBlockCandidate.singleBlock128.problem ()).gain B =
      (B.acceptProb ((Cslib.BitString.uniformList 256).bind StreamedRouterBlock.machine.run) -
        B.acceptProb (Cslib.BitString.uniformList 512)) ^ 2 ∧
    ((2:ℕ)^160 < (2*33788)^2 * 2^128 ∧ (2*33788)^2 * 2^128 ≤ 2^161) ∧
    ((2:ℕ)^156 < (2*8446)^2 * 2^128 ∧ (2*8446)^2 * 2^128 ≤ 2^157) := by
  sorry
