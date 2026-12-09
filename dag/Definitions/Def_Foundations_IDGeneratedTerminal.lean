import Definitions.Def_Foundations_IDRawTyped
import Definitions.Def_Foundations_IDInitialRegisters
/-! # Register readout after public generation of the initial transcript bank
One machine receives the public game input, keeps the resulting state during
all adversarial calls, and returns the final registers after halt or timeout. -/
namespace Foundations.IDGeneratedTerminal
open SigabaNeo Cslib IDHostCircuit IDTerminalPorts IDNormalizedPorts IDCheckedRegisters IDSessionKernel
private theorem done {τ : Type} (M : Machine) (o : Fin 1 × W → StateT τ PMF W) (q st w : W) (h : ℕ) (t : τ)
    (run : M.run (IDContinuationRun.packed q st [])=PMF.pure (encodeTuple [w,st])) :
    IDSessionHandler.serve M 0 h q st none o t=PMF.pure ((w,st),t) := by
  simp only [IDSessionHandler.serve,run,PMF.pure_map,(IDReturnFrames.pair w st).1,(IDReturnFrames.pair w st).2]
theorem fixed {τ : Type} (k : Config) (A : Machine 4) (time : A.time≤k.T) (vk : W) (ts : List W)
    (key : vk.length≤k.keySize) (supply : (encodeTuple ts).length≤k.U) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (o : O τ k.h) (x : W) (t : τ) :
    IDRawTyped.view (family (wide k A) (room k)) (IDTerminalState.driver A (room k)) (store vk (IDSessionResume.initial k.r k.h ts)) (encoded o) x t=
      (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)).map (fun a => (IDResumeRegisters.word a.2.1,a.2.2)) := by
  let B := IDTerminalState.driver A (room k)
  let a : Config := {k with T:=k.T+B.time}
  let J := IDTerminalState.host k o g
  let ask := fun ch : Fin 5 => fun q : W => fun s : IDSessionResume.State k.r k.h =>
    Fin.lastCases (motive:=fun _ => Option W) none (fun j => IDChallengePort.request j q s.1.1.1 s.1.1.2) ch
  have tm : B.time≤a.T := Nat.le_add_left .. 
  have ordinary (ch : Fin 4) (q : W) (s : IDSessionResume.State k.r k.h × τ) :
      J (ch.castSucc,q) s=joint o g (ch,q) s := by simp [J,IDTerminalState.host]
  have final (q : W) (s : IDSessionResume.State k.r k.h × τ) :
      J (Fin.last 4,q) s=PMF.pure (IDTerminalState.cut (room k) (IDResumeRegisters.word s.1),s) := by
    simp only [J,IDTerminalState.host,room,Fin.lastCases_last]
  have sim := IDRawTyped.run (family a (room k)) B (IDNormalizedWrapper.L a+room k)
    (encoded o) (store vk) (IDSessionSpace.Inv a.T k.U) ask J
    (fun s hs => stateFit a vk s key hs)
  have exec : IDRawTyped.view (family (wide k A) (room k)) (IDTerminalState.driver A (room k)) (store vk (IDSessionResume.initial k.r k.h ts)) (encoded o) x t =
      (B.runWith J x (IDSessionResume.initial k.r k.h ts,t)).map (fun y => (y.1,y.2.2)) := by
    apply sim _ _ _ _ (IDSessionSpace.fresh _ _ _ _ _ supply)
    · intro ch;induction ch using Fin.lastCases with
      | last => intro q s hq hs;simpa only [family,D,ask,IDRequestRoute.optionWord,Fin.lastCases_last,Option.elim_none,source] using GlueP.run_wordMP [] (source q vk s)
      | cast ch => intro q s hq hs;simpa only [family,D,ask,Fin.lastCases_castSucc,source,a] using decision a q vk s ch key hs (hq.trans tm)
    · intro ch;induction ch using Fin.lastCases with
      | last =>
        intro q s t hq hs
        rw [final,PMF.pure_map]
        simp only [family,P,ask,Fin.lastCases_last]
        apply done
        exact read_run ⟨N a,room k⟩ q vk s (payloadFit a q vk s key hs (hq.trans tm) none)
      | cast ch =>
        intro q s t hq hs
        rw [ordinary]
        simpa only [family,P,ask,Fin.lastCases_castSucc,a] using IDNormalizedWrapper.postLaw a o vk keep g law key ch q s t (hq.trans tm) hs
    · intro ch;induction ch using Fin.lastCases with
      | last => intro q s t _ hs v hv;rw [final,PMF.mem_support_pure_iff] at hv;subst v
                exact ⟨hs,(IDTerminalState.cutFit ..).trans (Nat.le_add_left ..)⟩
      | cast ch => intro q s t hq hs v hv;rw [ordinary] at hv
                   obtain ⟨hs',hw⟩ := IDNormalizedWrapper.bounded a o g ch q s t (hq.trans tm) hs v hv
                   exact ⟨hs',hw.trans (Nat.le_add_right ..)⟩
  rw [exec,show B.runWith J x (IDSessionResume.initial k.r k.h ts,t)=_ from IDTerminalState.run k A time o g x ts supply t,PMF.map_comp]
  rfl

def cap (k : Config) := 2*(ID.paramsWord k.p).length+2*k.keySize+2
noncomputable def machine (k : Config) (A : Machine 4) (M : Machine) :=
  IDRuntimeWrapper.machine (IDRawTyped.code (family (wide k A) (room k)))
    (IDInitialRegisters.machine M (cap k) A.time k.r) (cap k) 0 (IDTerminalState.driver A (room k))
theorem sampled {τ : Type} (k : Config) (A : Machine 4) (M : Machine) (time : A.time≤k.T) (vk : W)
    (key : vk.length≤k.keySize) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (o : O τ k.h) (t : τ)
    (budget : ∀ v∈(Probability.PMF.iid (M.run (IDRelayGame.input k.p vk)) A.time).support,
      (encodeTuple (List.ofFn v)).length≤k.U) :
    let x := IDRelayGame.input k.p vk
    (machine k A M).runWith (encoded o) x t=
      (Probability.PMF.iid (M.run x) A.time).bind (fun v =>
        (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h (List.ofFn v),t)).map
          (fun a => (IDResumeRegisters.word a.2.1,a.2.2))) := by
  intro x
  have hx : x.length≤cap k := by simp only [x,IDRelayGame.input,GGMRoutine.len_pair,cap];omega
  rw [machine,IDRuntimeWrapper.run _ _ _ _ _ _ _ hx,IDInitialRegisters.law M k.p _ _ _ k.h vk hx,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  exact fixed k A time vk _ key (budget v hv) keep g law o x t
end Foundations.IDGeneratedTerminal
