import Definitions.Def_Foundations_NestedCipherExample

open Foundations SigabaNeo NestedCipherExample

theorem Foundations.NestedCipher.variable_length_disclosure (l : ℕ) : Cipher.Correct (params l) (impl l) ∧ Cipher.SemanticallySecure (params l) (impl l) ∧
    observer.cost ≤ 100000000000000 ∧ ∀ b, (view l b).bind observer.run = PMF.pure [b] := by
  sorry
