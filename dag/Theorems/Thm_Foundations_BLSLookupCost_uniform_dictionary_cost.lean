import Definitions.Def_Foundations_BLSLookupCost

open SigabaNeo Foundations Foundations.ROM Foundations.BLSLookupCost

theorem Foundations.BLSLookupCost.uniform_dictionary_cost  : ∃ K d : ℕ, ∀ (I : Type) (x : Args) (code : I ↪ Word) (R : BLSRecognition.Message code) (B : ℕ),
    (BLSRecognizedLookup.guarded x.p R x.Q x.t x.L x.N B).M.cost ≤ K*(size x + R.machine.cost+B+1)^d := by
  sorry
