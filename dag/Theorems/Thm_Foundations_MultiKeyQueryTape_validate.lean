import Definitions.Def_Foundations_MultiKeyQueryTape

open Foundations SigabaNeo Cslib Foundations.MultiKeyQueryTape

theorem Foundations.MultiKeyQueryTape.validate (p : Cipher.Params) (b : Bool) (T : ℕ) :
    (machine p b T).cost ≤ bound p T ∧ ∀ q : List Bool, q.length ≤ T →
    (machine p b T).run q = PMF.pure (packet (CPACipher.lorPair p b q)) := by
  sorry
