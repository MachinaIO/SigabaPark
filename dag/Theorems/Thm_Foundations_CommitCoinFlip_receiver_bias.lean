import Definitions.Def_Foundations_Commitment
import Definitions.Def_Foundations_SemanticGuess

open Foundations SigabaNeo Cslib.Probability.PMF

theorem Foundations.CommitCoinFlip.receiver_bias (p : Commitment.Params) (impl : Impl Commitment.sig)
    (reply : List Bool → List Bool → PMF Bool) :
    let game := fun bit : Bool => (Commitment.setup p impl).bind fun pp =>
      (Commitment.commit p impl pp [bit]).bind fun co => reply pp co.1
    let output := (uniformOfFintype Bool).bind fun bit => (game bit).map fun r => bit ^^ r
    2 * |(output false).toReal - 1/2| = |(game false true).toReal - (game true true).toReal| := by
  sorry
