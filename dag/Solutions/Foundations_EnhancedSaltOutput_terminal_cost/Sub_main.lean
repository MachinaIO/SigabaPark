import Definitions.Def_Foundations_EnhancedSaltOutput

open Foundations Foundations.EnhancedSaltOutput SigabaNeo

theorem solution (b : ℕ) : (machine b).cost≤budget b := by
  exact Foundations.EnhancedSaltOutput.cost b
