import Definitions.Def_WE_QuantumCoset

open AdvancedEncryption.WE.QuantumCoset

/-- Quantum POVM indistinguishability bound: if two density profiles `ρ0, ρ1 : D → ℚ`
are within `L_1` distance `ε`, then no POVM element `M : D → ℚ` with `0 ≤ M x ≤ 1`
can distinguish them with advantage greater than `ε`. -/
theorem AdvancedEncryption.WE.QuantumCoset.quantum_indistinguishable_no_povm_dec
    (D : Type*) [Fintype D] (M ρ0 ρ1 : D → ℚ) (ε : ℚ)
    (hM : ∀ x : D, 0 ≤ M x ∧ M x ≤ 1)
    (hdist : l1DensityDist ρ0 ρ1 ≤ ε) :
    |povmExpect M ρ0 - povmExpect M ρ1| ≤ ε := by
  sorry
