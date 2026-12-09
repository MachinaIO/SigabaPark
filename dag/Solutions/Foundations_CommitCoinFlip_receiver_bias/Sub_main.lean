import Definitions.Def_Foundations_Commitment
import Definitions.Def_Foundations_SemanticGuess

open Foundations SigabaNeo Cslib.Probability.PMF

theorem solution (p : Commitment.Params) (impl : Impl Commitment.sig)
    (reply : List Bool → List Bool → PMF Bool) :
    let game := fun bit : Bool => (Commitment.setup p impl).bind fun pp =>
      (Commitment.commit p impl pp [bit]).bind fun co => reply pp co.1
    let output := (uniformOfFintype Bool).bind fun bit => (game bit).map fun r => bit ^^ r
    2 * |(output false).toReal - 1/2| = |(game false true).toReal - (game true true).toReal| := by
  intro game output
  have eq : output false = SemanticGuess.experiment game true := by
    simp only [output,SemanticGuess.experiment,PMF.bind_apply]
    congr 1
    funext b
    congr 1
    simp only [PMF.map_apply]
    congr 1
    funext r
    cases b <;> cases r <;> simp
  rw [eq]
  exact (SemanticGuess.advantage game).symm
