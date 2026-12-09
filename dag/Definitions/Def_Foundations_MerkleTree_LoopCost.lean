import Definitions.Def_Foundations_MerkleTree_LoopMachine
import Definitions.Def_Foundations_MerkleDamgard_LoopCost

/-!
# The cost of the Merkle tree loop machine

`loopM Mh pwh NR NQ N K` (`Def_Foundations_MerkleTree_LoopMachine`) re-enters one copy of the
hash machine `Mh`. If the bounds `NR`, `NQ`, `N` on the words its glue handles are linear in a
number `c ≥ cost(Mh)` (`NR + 1, NQ + 1, N ≤ κ (c + 1)`), its cost is at most `C · c^10`, with `C`
depending only on `κ`, `K` and the hash parameter word `pwh` written by the glue
(**`cost_loopM_le`**): degree `6` from the loop machine (`MLoop.cost_loopMachine_le_pow`) and `4`
from the quadratic clocks of the glue (`MDL.loopC_le` with `X = (c+1)²`).
-/

set_option linter.unusedSectionVars false

namespace Foundations.MerkleTree.MTL

open SigabaNeo SigabaNeo.Tape Foundations.MerkleDamgard.MDL

/-- **The cost of the loop machine** is at most `C · c^10`. -/
theorem cost_loopM_le (pwh : List Bool) (κ K : ℕ) : ∃ C : ℕ, ∀ (Mh : Machine) (c NR NQ N : ℕ),
    Mh.cost ≤ c → NR + 1 ≤ κ * (c + 1) → NQ + 1 ≤ κ * (c + 1) → N ≤ κ * (c + 1) →
    (loopM Mh pwh NR NQ N K).cost ≤ C * c ^ 10 := by
  obtain ⟨A, B, hPR⟩ := p2_tR pwh
  obtain ⟨A', B', hPQ⟩ := p2_tQ
  set R0 := XProg.toMachineT (tR pwh) 0 9 0
  set Q0 := XProg.toMachineT tQ 0 9 0
  set ρ := (A + 2 * B + 4) * κ ^ 2 + (A' + 2 * B' + 4) * κ ^ 2 + κ + 17 + R0.states + Q0.states +
    R0.descLen + Q0.descLen
  refine ⟨16 * LC ρ K, fun Mh c NR NQ N hMc hnR hnQ hN => ?_⟩
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost hMc
  set X := (c + 1) ^ 2
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hcX : c + 1 ≤ X := Nat.le_self_pow (by norm_num) _
  have hN' : N ≤ ρ * X := by
    have h2 : κ * (c + 1) ≤ κ * X := Nat.mul_le_mul_left _ hcX
    have h3 : κ * X ≤ ρ * X := Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    omega
  have hRt : (rM pwh NR).time ≤ ρ * X := by
    have h := time_toMachineT_le hPR 0 9 NR
    have h2 : (NR + 1) ^ 2 ≤ κ ^ 2 * X := by
      calc _ ≤ (κ * (c + 1)) ^ 2 := Nat.pow_le_pow_left hnR 2
        _ = κ ^ 2 * X := by ring
    have h3 := Nat.mul_le_mul_left (A + 2 * B + 4) h2
    have h4 : (A + 2 * B + 4) * (κ ^ 2 * X) ≤ ρ * X := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    exact h.trans (h3.trans h4)
  have hQt : (qM NQ).time ≤ ρ * X := by
    have h := time_toMachineT_le hPQ 0 9 NQ
    have h2 : (NQ + 1) ^ 2 ≤ κ ^ 2 * X := by
      calc _ ≤ (κ * (c + 1)) ^ 2 := Nat.pow_le_pow_left hnQ 2
        _ = κ ^ 2 * X := by ring
    have h3 := Nat.mul_le_mul_left (A' + 2 * B' + 4) h2
    have h4 : (A' + 2 * B' + 4) * (κ ^ 2 * X) ≤ ρ * X := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    exact h.trans (h3.trans h4)
  have r1 : 17 ≤ ρ := by simp only [ρ]; omega
  have r2 : R0.states ≤ ρ := by simp only [ρ]; omega
  have r3 : Q0.states ≤ ρ := by simp only [ρ]; omega
  have r4 : R0.descLen ≤ ρ := by simp only [ρ]; omega
  have r5 : Q0.descLen ≤ ρ := by simp only [ρ]; omega
  have hloop := loopC_le (rM pwh NR) (qM NQ) N K ρ X hX hRt hQt hN'
    (by rw [rM, tapes_toMachineT]; exact r1) (by rw [qM, tapes_toMachineT]; exact r1)
    (by rw [rM, states_toMachineT']; exact r2) (by rw [qM, states_toMachineT']; exact r3)
    (by rw [rM, descLen_toMachineT]; exact r4) (by rw [qM, descLen_toMachineT]; exact r5)
  have hH := MLoop.cost_loopMachine_le_pow Mh (rM pwh NR) (qM NQ) N K
  have hX2 : X ^ 2 ≤ 16 * c ^ 4 := by
    have : c + 1 ≤ 2 * c := by omega
    calc X ^ 2 = (c + 1) ^ 4 := by ring
      _ ≤ (2 * c) ^ 4 := Nat.pow_le_pow_left this 4
      _ = 16 * c ^ 4 := by ring
  calc (loopM Mh pwh NR NQ N K).cost ≤ MLoop.loopC (rM pwh NR) (qM NQ) N K * Mh.cost ^ 6 := hH
    _ ≤ (LC ρ K * X ^ 2) * c ^ 6 := Nat.mul_le_mul hloop (Nat.pow_le_pow_left hMc 6)
    _ ≤ (LC ρ K * (16 * c ^ 4)) * c ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX2)
    _ = 16 * LC ρ K * c ^ 10 := by ring

end Foundations.MerkleTree.MTL
