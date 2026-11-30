import Definitions.Def_Foundations_MultiKeyLocalTape

open Foundations SigabaNeo Cslib Foundations.MultiKeyLocalTape

theorem Foundations.MultiKeyLocalTape.local_challenger (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (T : ℕ) :
    (machine p I b T).cost ≤ budget p T (I.machine Cipher.Alg.enc).cost ∧ ∀ q : List Bool, q.length ≤ T →
      (machine p I b T).run q = (match CPACipher.lorPair p b q with
        | none => PMF.pure [] | some m => Cipher.cipherLaw p I m) := by
  sorry
