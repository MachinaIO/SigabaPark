import Definitions.Def_Foundations_SemanticGuess

open SigabaNeo Foundations SemanticGuess

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine 1) :
    |outputsOne (Cipher.ssExp p I false A) - outputsOne (Cipher.ssExp p I true A)| =
      2 * |((experiment (fun b => outputBit (Cipher.ssExp p I b A))) true).toReal - 1/2| := by
  simpa only [output_probability] using advantage (fun b => outputBit (Cipher.ssExp p I b A))
