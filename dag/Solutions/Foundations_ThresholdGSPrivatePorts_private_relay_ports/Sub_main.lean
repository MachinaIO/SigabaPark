import Definitions.Def_Foundations_ThresholdGSPrivatePorts

open Foundations
open Foundations.ThresholdGSPrivatePorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM MRoutine EtMR ElGamalM GGMHM GlueP NonceRouteWorkspace
open Foundations.ThresholdGSPrivatePorts

theorem solution {τ : Type} (I : Machine) (P : Procs) (T L : ℕ) (O : Fin 2 × W → StateT τ PMF W)
    (o : Fin 4) (q s : W) (hq : q.length≤T) (hs : s.length≤cap I P T L) :
    Relay.FwdRuns O (ports I P T L o) (Inline.layout q [] s)
      (fun t => (host I P L O (o,q) (s,t)).map (fun z => (Inline.layout q z.1 z.2.1,z.2.2))) := by
  apply Foundations.ThresholdGSPrivatePorts.route (I:=I) (P:=P) (T:=T) (L:=L) (O:=O) (o:=o) (q:=q) (s:=s) (hq:=hq) (hs:=hs) <;> assumption
