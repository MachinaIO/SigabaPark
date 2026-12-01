import Definitions.Def_Foundations_ThresholdBLSViewPort

/-! The adaptive host keeps its setup record private throughout the interaction. -/
namespace Foundations.ThresholdBLSPrivatePorts
open SigabaNeo Cslib Turing MRoutine CSM
open ThresholdGSPrivatePorts (W Procs mc cap respond)

noncomputable def ports (I : Machine) (P : Procs) (T L : ℕ) :=
  let B := cap I P T L
  let old := ThresholdGSPrivatePorts.ports I P T L
  Fin.append (fun o : Fin 2 => old (o.castAdd 2))
    ![ThresholdPaddedPort.routine 2 (mc I P B) T B (ThresholdBLSViewPort.program I.time),old 3]

noncomputable def host {τ : Type} (I : Machine) (P : Procs) (L : ℕ) (O : Fin 2 × W → StateT τ PMF W) :
    Fin 4 × W → StateT (W × τ) PMF W := fun (o,q) (s,t) => Fin.append
      (fun i => (respond P L O s (i,q) t).map (fun v => (v.1,s,v.2)))
      ![PMF.pure (ThresholdBLSViewPort.result I.time q s,s,t),(I.run q).map (fun v => ([],v,t))] o

theorem route {τ : Type} (I : Machine) (P : Procs) (T L : ℕ) (O : Fin 2 × W → StateT τ PMF W)
    (o : Fin 4) (q s : W) (hq : q.length≤T) (hs : s.length≤cap I P T L) :
    Relay.FwdRuns O (ports I P T L o) (Inline.layout q [] s)
      (fun t => (host I P L O (o,q) (s,t)).map (fun z => (Inline.layout q z.1 z.2.1,z.2.2))) := by
  induction o using Fin.addCases (m:=2) (n:=2) with
  | left i =>
    simpa only [ports,host,ThresholdGSPrivatePorts.host,Fin.append,Fin.addCases_left] using
      ThresholdGSPrivatePorts.route I P T L O (i.castAdd 2) q s hq hs
  | right i =>
    fin_cases i
    · have h := ThresholdPaddedPort.runs O (mc I P (cap I P T L)) T (cap I P T L) (ThresholdBLSViewPort.program I.time)
        (ThresholdBLSViewPort.flags ..).1 (ThresholdBLSViewPort.flags ..).2 q s _ s hq (by unfold cap;omega) hs
        (ThresholdBLSViewPort.law I.time q s)
      change Relay.FwdRuns O (ThresholdPaddedPort.routine 2 (mc I P (cap I P T L)) T (cap I P T L) (ThresholdBLSViewPort.program I.time)) _ (fun t => (PMF.pure (_,s,t)).map _)
      simpa only [PMF.pure_map] using h
    · exact ThresholdGSPrivatePorts.route I P T L O 3 q s hq hs

end Foundations.ThresholdBLSPrivatePorts
