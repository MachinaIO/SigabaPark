import Definitions.Def_Foundations_IDOptionalPort

open SigabaNeo Foundations Foundations.IDOptionalPort Foundations.MRoutine

/-- Polynomial time and state count for the conditional verifier port. -/
theorem Foundations.IDOptionalPort.optional_cost {ops : ℕ} (M : Machine) (op : Fin ops) (B lim : ℕ) :
    let H := fwdF (routed M op lim) (ticks B lim)
    H.time ≤ (lim+1)*(2*(B+(lim+1))+5)+4*B+3*lim+14 ∧
      Fintype.card H.State ≤ 60*(lim+1)+16 := by
  sorry
