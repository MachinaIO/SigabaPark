import Definitions.Def_WE_QuantumCoset

open AdvancedEncryption.WE.QuantumCoset

theorem solution
    (n : ℕ) (A : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ A)]
    (s1 s2 : Fin n → ZMod 2) (h : s1 - s2 ∉ A) :
    innerProd (cosetIndicator A s1) (cosetIndicator A s2) = 0 := by
  unfold innerProd
  apply Finset.sum_eq_zero
  intro x _
  unfold cosetIndicator
  by_cases h1 : x - s1 ∈ A
  · have h2 : x - s2 ∉ A := by
      intro h2
      have hdiff : (x - s2) - (x - s1) ∈ A := A.sub_mem h2 h1
      have heq : (x - s2) - (x - s1) = s1 - s2 := by abel
      rw [heq] at hdiff
      exact h hdiff
    simp [h1, h2]
  · simp [h1]
