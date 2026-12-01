import Definitions.Def_Foundations_ThresholdBLSUnframe

namespace Foundations.ThresholdBLSUnframe
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM NumberKit

theorem _root_.solution (B : ℕ) (xs : List Word) (fit : (encodeTuple xs).length≤B) :
    (machine B).run (encodeTuple xs)=PMF.pure xs.flatten := by
  apply Foundations.ThresholdBLSUnframe.law <;> assumption
end Foundations.ThresholdBLSUnframe
