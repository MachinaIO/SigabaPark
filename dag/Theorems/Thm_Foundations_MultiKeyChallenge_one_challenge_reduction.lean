import Definitions.Def_Foundations_MultiKeyAverage

open Foundations SigabaNeo Cslib Foundations.MultiKeyChallenge

theorem Foundations.MultiKeyChallenge.one_challenge_reduction (p : Cipher.Params) (I : Impl Cipher.sig) (N : ℕ) (A : Machine 1) :
    (∀ m, ProbComp.eval (draw p I m) = Cipher.cipherLaw p I m) ∧
    ProbOracleComp.IsQueryBounded (average p I N A) 1 ∧
    (∀ j b, experiment p I (N+1) j A b = game p I (N+1) (cut j b) A) ∧
    |outputsOne (game p I (N+1) (N+1) A) - outputsOne (game p I (N+1) 0 A)| =
      (N+1 : ℕ)*|outputsOne (reduced p I N A false) - outputsOne (reduced p I N A true)| := by
  sorry
