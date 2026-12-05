import Definitions.Def_Foundations_SAEPFrameStack

namespace Foundations.SAEPFrameStack
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM ElGamalM GGMHM GlueP


theorem stack_cost : ∃ K d : ℕ,∀ L,(push L).cost+(pop L).cost≤K*(L+1)^d := by
  sorry

end Foundations.SAEPFrameStack
