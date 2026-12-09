import Definitions.Def_Foundations_ThresholdAccountPorts
import Definitions.Def_Foundations_SigChallengeIDHostDriver
import Definitions.Def_Foundations_ThresholdAdaptiveCost

/-! One-port tape compiler for the all-but-one frame reduction. The original
machine receives the five-field framing input. Signing is relayed unchanged,
and after the original clock expires the final channel extracts the victim row. -/
namespace Foundations.ThresholdAccountMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ThresholdAccountPorts
open ThresholdAdaptiveMachine (family clock local_law layout)
open ThresholdSetupPacket (table)
abbrev Wd := List Bool
structure Parameters where
  p : ThresholdSig.Params
  B : ℕ
  j : ℕ
  before : Wd
  afterKey : Wd
  skip : ℕ
  keyCap : ℕ
  pre : Wd
  post : Wd
  inputCap : ℕ
  outputCap : ℕ

namespace Parameters
variable (d : Parameters)
def limit := 1+d.before.length+d.keyCap+d.afterKey.length
def readCap := d.pre.length+4*d.limit+2+d.post.length
def installed (w : Wd) := ThresholdSetupPacket.fresh (ThresholdSessionInit.embedded d.before d.afterKey d.skip d.keyCap w)
def visible (s : Wd) := view d.pre d.post s
noncomputable def finalWord (w : Wd) := (GenericThresholdSig.Adaptive.submission d.p d.B d.j w).take d.outputCap

theorem installed_width (w : Wd) : (d.installed w).length≤d.limit := by
  have := ThresholdSessionInit.width d.before d.afterKey d.skip d.keyCap w
  simp [installed,ThresholdSetupPacket.fresh,limit];omega

theorem visible_width (s : Wd) (h : s.length≤d.limit) : (d.visible s).length≤d.readCap := by
  simp [visible,readCap,view,GGM.length_encodeTuple'];omega

noncomputable def driver (A : Machine 1) := SigChallengeIDHostDriver.driver A d.readCap d.inputCap d.outputCap
def code (Q : ℕ) (i : Fin 3) : Prog 42 := if i=0 then fetch d.pre d.post d.limit else
  if i=1 then clipped Q d.p.n d.p.t d.B d.j d.outputCap else ThresholdSessionInit.initP d.before d.afterKey d.skip d.keyCap
def reply (R : ℕ) := max R (max d.readCap d.outputCap)
noncomputable def programs (Q : ℕ) (i : Fin 3) := XProg.prog (d.code Q i)
noncomputable def machine (A : Machine 1) (R : ℕ) :=
  let V := d.driver A
  let P := d.programs V.time
  InlineFwd.fwdMachine (m:=39) (family P V.time (d.reply R) d.limit) V [] (clock P V.time (d.reply R) d.limit) (d.reply R)

noncomputable def result (i : Fin 3) (q s : Wd) : Wd × Wd := if i=0 then (d.visible s,s) else
  if i=1 then (d.finalWord q,s) else ([],d.installed q)

theorem code_law (Q : ℕ) (i : Fin 3) (q s : Wd) (hq : q.length≤Q) (hs : s.length≤d.limit) :
    (d.programs Q i).WF ∧ (d.programs Q i).law (table q [] s) =
      PMF.pure (table q (d.result i q s).1 (d.result i q s).2) := by
  have help (p : Prog 42) (hf : p.LoopFree) (hc : p.CoinFree) (a t : Wd)
      (h : p.run (table q [] s)=table q a t) :
      (XProg.prog p).WF ∧ (XProg.prog p).law (table q [] s)=PMF.pure (table q a t) := by
    exact ⟨ElGamalM.wf_of_lf _ hf,by simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ hc,h]⟩
  fin_cases i
  · exact help _ (fetch_shape ..).1 (fetch_shape ..).2.1 _ _ (fetch_run _ _ _ _ _ hs)
  · exact help _ (clipped_shape ..).1 (clipped_shape ..).2.1 _ _ (clipped_run d.p _ _ _ _ _ _ hq)
  · exact help _ (ThresholdSessionInit.shape ..).1 (ThresholdSessionInit.shape ..).2.1 _ _ (ThresholdSessionInit.init_run ..)

noncomputable def step {τ : Type} (O : Fin 1 × Wd → StateT τ PMF Wd) (q : Fin 1 × Wd)
    (s : Wd × τ) := (O q s.2).map (fun z => (z.1,s.1,z.2))
noncomputable def OView {τ : Type} (O : Fin 1 × Wd → StateT τ PMF Wd) :=
  SigChallengeIDHostDriver.ports (fun w (s : Wd × τ) => PMF.pure (d.installed w,s.2))
    (fun s => d.visible s.1) (step O) (fun w s => PMF.pure (d.finalWord w,s))

theorem run {τ : Type} (A : Machine 1) (R : ℕ) (O : Fin 1 × Wd → StateT τ PMF Wd)
    (bounded : ∀ w t z,z∈(O (0,w) t).support → z.1.length≤R)
    (x : Wd) (hx : x.length≤d.inputCap) (t : τ) :
    (d.machine A R).runWith O x t =
      (A.runWith O (d.visible (d.installed x)) t).map (fun z => (d.finalWord z.1,z.2)) := by
  let V := d.driver A
  let P := d.programs V.time
  let L := d.reply R
  let J := d.OView O
  have zero (q : Wd) (s : Wd × τ) : J (0,q) s = (O (0,q) s.2).map (fun z => (z.1,s.1,z.2)) := rfl
  have succ (i : Fin 3) (q : Wd) (s : Wd × τ) : J (i.succ,q) s =
      PMF.pure ((d.result i q s.1).1,(d.result i q s.1).2,s.2) := by
    fin_cases i
    · rfl
    · rfl
    · exact PMF.pure_map ..
  have phys := InlineFwd.runWith_fwdMachine (m:=39) (family P V.time L d.limit) V [] (clock P V.time L d.limit) L
    O id (fun s : Wd => s.length≤d.limit) J (fun o => Finset.single_le_sum (f:=fun i => (family P V.time L d.limit i).time) (fun i _ => Nat.zero_le _) (Finset.mem_univ o))
    (by
      intro o q s hq hs
      induction o using Fin.cases with
      | zero =>
        have len (t) (z) (hz : z∈(O (0,q) t).support) : z.1.take L=z.1 :=
          List.take_of_length_le ((bounded q t z hz).trans (le_max_left ..))
        have h := ThresholdAdaptiveForward.runs O 0 V.time L d.limit q s hq hs
        have eq : (fun t => (J (0,q) (s,t)).map (fun r => (layout q r.1 r.2.1,r.2.2))) =
            (fun t => (O (0,q) t).map (fun z => (layout q (z.1.take L) s,z.2))) := by
          funext t
          rw [zero,PMF.map_comp]
          apply Probability.PMF.map_congr_on_support
          intro z hz
          simp [Function.comp_def,len t z hz]
        exact eq.symm ▸ h
      | succ i =>
        have spec := d.code_law V.time i q s hq hs
        have h := local_law O (P i) spec.1 (V.time+d.limit) q s (by omega) (by omega)
        simp only [show (P i).law (layout q [] s)=_ from spec.2,PMF.pure_map] at h
        simp only [succ,PMF.pure_map]
        exact h)
    (by
      intro o q s t hq hs r hr
      induction o using Fin.cases with
      | zero =>
        rw [zero] at hr
        obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        exact ⟨hs,(bounded q t z hz).trans (le_max_left ..)⟩
      | succ i =>
        rw [succ] at hr
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hr
        fin_cases i
        · exact ⟨hs,(d.visible_width s hs).trans ((le_max_left ..).trans (le_max_right ..))⟩
        · exact ⟨hs,(List.length_take_le ..).trans ((le_max_right ..).trans (le_max_right ..))⟩
        · exact ⟨d.installed_width q,Nat.zero_le _⟩) [] (by simp) rfl x t
  change (d.machine A R).runWith O x t = _ at phys
  rw [phys]
  have dl := SigChallengeIDHostDriver.law A d.readCap d.inputCap d.outputCap
    (fun w (s : Wd × τ) => PMF.pure (d.installed w,s.2)) (fun s => d.visible s.1) (step O)
    (fun w s => PMF.pure (d.finalWord w,s)) x ([],t) hx
    (by intro z hz;obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;exact d.visible_width _ (d.installed_width x))
    (by intro w v z hz;obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;exact List.length_take_le ..)
  change V.runWith J x ([],t)=_ at dl
  rw [dl,PMF.pure_bind,← PMF.bind_pure_comp,PMF.bind_bind]
  have state := Relay.runWith_stateMap O (step O) (fun t => (d.installed x,t)) (fun _ _ => rfl)
    (A.machine.runOracle A.time (d.visible (d.installed x))) t
  change A.runWith (step O) _ (d.installed x,t)=_ at state
  rw [state,PMF.bind_map]
  simp [PMF.pure_bind,PMF.bind_pure_comp,Function.comp_def]
  exact PMF.bind_pure_comp _ _

end Parameters

end Foundations.ThresholdAccountMachine
