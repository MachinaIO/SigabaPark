import Definitions.Def_Foundations_HybridROMDomainMachine

namespace Foundations.HybridROMDomainMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP


theorem _root_.solution : ∃ K d : ℕ, ∀ n (D F : Machine),
    (machine n D F).cost ≤ K*(n+1)^d*D.cost*F.cost := by
  exact uniform

end Foundations.HybridROMDomainMachine
