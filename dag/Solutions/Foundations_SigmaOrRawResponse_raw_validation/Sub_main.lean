import Definitions.Def_Foundations_SigmaOrRawResponse

namespace Foundations.SigmaOrRawResponse
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GGMHM GlueP ElGamalM ShamirRoot Turing.MultiTapeTM

theorem _root_.solution (N : ℕ) (q : W) (hq : q.length≤N) : (stage N).M.run q=PMF.pure (checked q) := by
  apply run <;> assumption

end Foundations.SigmaOrRawResponse
