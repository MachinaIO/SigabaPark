import Definitions.Def_Foundations_IDOptionalPort

open SigabaNeo Cslib Foundations Foundations.IDOptionalPort Foundations.ElGamalM Foundations.EtMR Foundations.CSM.QueryPhase SigabaNeo.Tape

/-- A bounded external call issues exactly the selected four-channel payload, including a forwarded empty message, and leaves every register intact on a local decision. -/
theorem solution {ops : ℕ} (M : Machine) (op : Fin ops) (lim B : ℕ) (q : W) (v : Store 42)
    (req : Option W) (routedWord : v 36=IDRequestRoute.optionWord req) (fit : Fits v (fun _ => B))
    (out : v 37=[]) (mark : v 35=[]) :
    At (routed M op lim) (ticks B lim) (G M q v)
      (match req with
       | none => pure (G M q v)
       | some w => effect M op lim q (Function.update v 36 (port lim (some w))) (some w)) := by
  exact routed_executes M op lim B q v req routedWord fit out mark
