import Definitions.Def_Foundations_SAEPFrameStack

namespace Foundations.SAEPFrameStack
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM ElGamalM GGMHM GlueP


theorem _root_.solution : ∃ K d : ℕ,∀ L,(push L).cost+(pop L).cost≤K*(L+1)^d := by
  exact uniform

end Foundations.SAEPFrameStack
