import Definitions.Def_Foundations_OAEPImageValidity

namespace Foundations.OAEPImageValidity
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP


theorem tagged_inverter_cost : ∃ K : ℕ, ∀ n (A : Machine), (solver n A).cost ≤ K*(n+1)^2*A.cost := by
  sorry

end Foundations.OAEPImageValidity
