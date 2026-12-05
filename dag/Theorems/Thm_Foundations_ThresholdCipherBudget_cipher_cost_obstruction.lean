import Definitions.Def_Foundations_ThresholdCipherBudget

open Foundations SigabaNeo Cslib  Foundations.ThresholdCipherBudget
open scoped ENNReal

theorem Foundations.ThresholdCipherBudget.cipher_cost_obstruction (C d : ℕ) (M : ℕ → Machine) (input : ℕ → Word)
    (implements : ∀ n,pad (List.replicate n false)∈((M n).run (input n)).support) :
    ∃ n,(M n).cost>C*(n+1)^d := by
  sorry
