import Definitions.Def_WE_QuantumCoset

open AdvancedEncryption.WE.QuantumCoset

/-- Distinct coset states `|A + s1⟩` and `|A + s2⟩` over `F_2^n` are exactly orthogonal
whenever `s1 - s2 ∉ A`: their unnormalized indicator inner product vanishes. -/
theorem AdvancedEncryption.WE.QuantumCoset.coset_orthogonal_distinct_shifts
    (n : ℕ) (A : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ A)]
    (s1 s2 : Fin n → ZMod 2) (h : s1 - s2 ∉ A) :
    innerProd (cosetIndicator A s1) (cosetIndicator A s2) = 0 := by
  sorry
