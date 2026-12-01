import Definitions.Def_Foundations_IDDispatchResources

open SigabaNeo Foundations Foundations.IDDispatchResources Foundations.MRoutine Foundations.EtMR

/-- Both forwarding modes share a polynomial bound on the clock, finite control and ternary tape alphabet factor of the composed external-call phase. -/
theorem Foundations.IDDispatchResources.port_uniform : ∃ K d : ℕ,∀ (s : Setting) {ops : ℕ} (op : Fin ops),
    let D := decider s
    let H := fwdF (IDDispatchCall.engine D op s.limit) (IDDispatchCall.clock D (envelope s) s.limit)
    3^(nT D)+Fintype.card H.State+H.time ≤ K*(size s+1)^d := by
  sorry
