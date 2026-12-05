import Definitions.Def_Foundations_FOElGamalROMSolver

namespace Foundations.FOElGamalROMSolver
open SigabaNeo Cslib Probability.PMF LinearSigma.Generic Turing.MultiTapeTM
open FOElGamalInversion


theorem _root_.solution : ∃ K d : ℕ,∀ {q t : ℕ} [NeZero q] {G : Type} [Fintype G] [AddCommGroup G]
    {g : ZMod q ≃ G} (P : Format g t) (h : ROM.Params) (A : Machine 1),
    (closed P h A).cost ≤ K*(P.cap+1)^2*(t+1)^4*P.prep.cost*
      (h.maxInput+h.outLen+A.cost+1)^d*P.subtract.cost := by
  exact uniform

end Foundations.FOElGamalROMSolver
