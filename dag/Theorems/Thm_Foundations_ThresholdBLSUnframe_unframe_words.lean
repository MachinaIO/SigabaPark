import Definitions.Def_Foundations_ThresholdBLSUnframe

namespace Foundations.ThresholdBLSUnframe
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM NumberKit

theorem unframe_words (B : ℕ) (xs : List Word) (fit : (encodeTuple xs).length≤B) :
    (machine B).run (encodeTuple xs)=PMF.pure xs.flatten := by
  sorry
end Foundations.ThresholdBLSUnframe
