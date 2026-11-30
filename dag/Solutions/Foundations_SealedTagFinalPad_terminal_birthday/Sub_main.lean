import Definitions.Def_Foundations_SealedTagFinalPad

open Foundations
open Cslib Probability.PMF RandomNonceCollision
open Foundations.SealedTagFinalPad

theorem solution {α : Type} (v k Q : ℕ) (pick : Nonces v Q → Keys k Q → PMF (X v × α))
    (reply : α → Y k → PMF Bool) :
    |(tableGame v k Q pick reply true).toReal - (independentGame v k Q pick reply true).toReal| ≤
      (Q.choose 2 : ℝ)/2^v := by
  exact SealedTagFinalPad.bound v k Q pick reply
