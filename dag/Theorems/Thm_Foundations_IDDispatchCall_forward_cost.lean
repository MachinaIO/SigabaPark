import Definitions.Def_Foundations_IDDispatchCall

open SigabaNeo Foundations Foundations.IDDispatchCall Foundations.MRoutine

/-- The joint resource bound includes the dispatch machine, the snapshot bound and the host answer limit. -/
theorem Foundations.IDDispatchCall.forward_cost {ops : ℕ} (D : Machine) (op : Fin ops) (lim B : ℕ) :
    let H := fwdF (engine D op lim) (clock D B lim)
    H.time ≤ 30*D.cost^2+2*B+(lim+1)*(2*(B+(lim+1))+5)+4*B+3*lim+24 ∧
      Fintype.card H.State ≤ 20*D.cost^2+60*(lim+1)+80 := by
  sorry
