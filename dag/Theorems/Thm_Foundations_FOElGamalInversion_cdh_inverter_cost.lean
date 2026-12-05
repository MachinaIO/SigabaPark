import Definitions.Def_Foundations_FOElGamalInversion

namespace Foundations.FOElGamalInversion
open SigabaNeo Cslib Probability.PMF LinearSigma.Generic Turing.MultiTapeTM


theorem cdh_inverter_cost : ∃ K : ℕ, ∀ {q t : ℕ} [NeZero q] {G : Type} [Fintype G] [AddCommGroup G]
    {g : ZMod q ≃ G} {A : Solver G} (P : Ops g A t),
    (machine P).cost ≤ K*(P.cap+1)^2*(t+1)^4*P.prep.cost*P.attack.cost*P.subtract.cost := by
  sorry

end Foundations.FOElGamalInversion
