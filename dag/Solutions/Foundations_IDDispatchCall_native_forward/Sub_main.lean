import Definitions.Def_Foundations_IDDispatchCall

open SigabaNeo Cslib Foundations Foundations.IDDispatchCall Foundations.IDOptionalPort Foundations.MRoutine Foundations.ElGamalM Foundations.EtMR SigabaNeo.Tape

/-- Execute the four-channel decision machine and its conditional external port on shared tapes with a stateful host. -/
theorem solution {ops h : ℕ} {τ : Type} (i : IDRequestRoute.Arg) (marked : Bool) (ch : Fin 4)
    (q : W) (active : Bool) (tag : W) (slots : Fin i.r → IDNormalSlot.Slot h)
    (tagOk : ∃ j : Fin i.r, tag=unary j)
    (cap : (IDRequestRoute.packet q active tag slots).length ≤ i.N)
    (op : Fin ops) (lim B : ℕ) (v : Store 42)
    (packet : v 40=IDRequestRoute.packet q active tag slots) (fit : Fits v (fun _ => B))
    (dt : (((IDRequestRoute.route marked ch).gate i).M).time≤B)
    (blank : v 41=[]) (out : v 37=[]) (mark : v 35=[]) (O : Fin ops × W → StateT τ PMF W) :
    let D := ((IDRequestRoute.route marked ch).gate i).M
    Relay.FwdRuns O (fwdF (engine D op lim) (clock D B lim)) (G D q v)
      (ProbOracleComp.runWith O (result D op lim q v (IDRequestRoute.target marked ch q active tag slots))) := by
  exact dispatcher i marked ch q active tag slots tagOk cap op lim B v packet fit dt blank out mark O
