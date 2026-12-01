import Definitions.Def_Foundations_SAEPFrameStack

namespace Foundations.SAEPFrameStack
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM ElGamalM GGMHM GlueP


theorem _root_.solution (L W : ℕ) (f : Frame) (stack : List Frame) (fit : (tape W (f::stack)).length≤L) :
    (pop L).run (tape W (f::stack))=PMF.pure (encodeTuple [pack W f,tape W stack]) := by
  exact pop_law L W f stack fit

end Foundations.SAEPFrameStack
