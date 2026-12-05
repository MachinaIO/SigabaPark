import Definitions.Def_Foundations_IDChallengePort

open SigabaNeo Cslib Foundations Foundations.IDDispatchCall Foundations.IDOptionalPort Foundations.IDChallengePort Foundations.MRoutine Foundations.EtMR SigabaNeo.Tape
open Foundations.IDRequestRoute (Arg)

/-- A single external challenge port serves only a fresh open, with transcript queries answered locally and no calls in the zero-session case. -/
theorem solution {h : ℕ} {τ : Type} (i : Arg) (ch : Fin 4) (q : IDHostCircuit.W) (active : Bool)
    (ss : Fin i.r → IDNormalSlot.Slot h) (cap : (IDRequestRoute.packet q active [] ss).length ≤ i.N)
    (lim B : ℕ) (v : Store 42) (pkt : v 40=IDRequestRoute.packet q active [] ss)
    (fit : Fits v (fun _ => B)) (dt : (gate i ch).time ≤ B)
    (blank : v 41=[]) (out : v 37=[]) (mark : v 35=[]) (O : Fin 1 × IDHostCircuit.W → StateT τ PMF IDHostCircuit.W) :
    let D := gate i ch
    Relay.FwdRuns O (fwdF (engine D (0:Fin 1) lim) (clock D B lim)) (G D q v)
      (ProbOracleComp.runWith O (result D 0 lim q v (request ch q active ss))) := by
  exact forwards i ch q active ss cap lim B v pkt fit dt blank out mark O
