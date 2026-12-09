import Definitions.Def_Foundations_OAEPImageValidity

namespace Foundations.OAEPImageValidity
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP


theorem _root_.solution : ∃ K : ℕ, ∀ n (A : Machine), (solver n A).cost ≤ K*(n+1)^2*A.cost := by
  exact uniform

end Foundations.OAEPImageValidity
