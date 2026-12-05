import Definitions.Def_Foundations_RandomNonceCollision

open Foundations SigabaNeo Cslib Foundations.RandomNonceCollision Cslib.Probability.PMF

theorem Foundations.RandomNonceCollision.birthday_loss (v k Q : ℕ) :
    dist (joint v k Q false) (joint v k Q true) ≤ (Q.choose 2 : ℝ)/(2^v) ∧
    ∀ A : Nonces v Q × Keys k Q → PMF Bool,
    |(((joint v k Q false).bind A) true).toReal-(((joint v k Q true).bind A) true).toReal| ≤
      (Q.choose 2 : ℝ)/(2^v) := by
  sorry
