import Definitions.Def_Foundations_IBEKeySign

open Cslib Foundations Foundations.IBEKeySign 

theorem Foundations.IBEKeySign.adaptive_signature_bound {I K M C R : Type} [DecidableEq I] [DecidableEq M] [Fintype M] [Nonempty M] [Fintype R] [Nonempty R] (A : R → DigestMAC.Forger I K) (extract : R → ℕ → I → K) (enc : R → I → M → C) (dec : R → K → C → Option M) :
    forgery A extract enc dec ≤ |leftRight A extract enc dec true-leftRight A extract enc dec false| +
      1/(Fintype.card M : ℝ) := by sorry
