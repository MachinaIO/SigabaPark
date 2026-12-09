import Definitions.Def_Foundations_OutQuery
import Definitions.Def_Foundations_InlineForward

/-!
# Halting within the clock: the forwarding inliner and the input submitter

Companion of `Def_Foundations_OutQuery`, whose transformer `outQuery` needs the machine it wraps to
halt within its clock (`OutQ.Halts`). This file proves:

* **`InlineFwd.halts_fwdMachine`**: the inlined machine with forwarding handlers
  (`Def_Foundations_InlineForward`) always halts within its clock, under the hypotheses of its law
  `runWith_fwdMachine` (the simulation `lawO_sim` already shows that the inlined machine halts; this
  is the same chain of phase lemmas as `lawO_fwdM`, keeping the halting half). The inlined machine
  simulates its argument with its own clock, so it halts **whatever** the machine it inlines.
* **`InSubmit.runWith_submit_le`**, **`InSubmit.halts_submit_le`**: the input submitter
  `submit A N` (`Def_Foundations_InputSubmit`) on inputs of length **at most** `N` (not only `N`),
  when `A` halts within its clock: the prefix then leaves `A` at least its clock, and a halting
  machine run longer has the same law (`OutQ.law_extend`).
-/

set_option linter.unusedSectionVars false

namespace Foundations.InlineFwd

open SigabaNeo SigabaNeo.Inline Cslib Turing MultiTapeMachine Foundations.Relay

section HaltMain

variable {τ : Type} {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool) {x : List Bool}
  (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))

/-- **The inlined machine halts within its clock.** -/
theorem halts_fwdM {σ : Type} (enc : σ → List Bool) (InvS : σ → Prop) (L Q : ℕ)
    (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool))
    (hQ : ∀ o, (Hf o).time ≤ Q)
    (hH : ∀ o b s, b.length ≤ T → InvS s → FwdRuns O' (Hf o) (layout b [] (enc s))
      (fun t => (Oj (o, b) (s, t)).map fun r => (layout b r.1 (enc r.2.1), r.2.2)))
    (hInv : ∀ o b s t, b.length ≤ T → InvS s → ∀ r ∈ (Oj (o, b) (s, t)).support,
      InvS r.2.1 ∧ r.1.length ≤ L)
    (s₀ : σ) (hs₀ : InvS s₀) (henc : enc s₀ = ws) (t : τ) :
    ∀ g ∈ (lawO (fwdM Hf A T ws) O'
        (fwdTime T (clockDigits kA T).length Q L ops ws.length)
        ((fwdM Hf A T ws).initialConfig x) t).support, g.1.tapes.state = none := by
  intro g hg
  obtain ⟨tp, htp, hprep⟩ := lawLin_prep (x := x) (H₀ Hf) (Mw A ws) T
  have hsplit : fwdTime T (clockDigits kA T).length Q L ops ws.length =
      tp + ((2 * ws.length + 1) + ((4 * T + 4 * (clockDigits kA T).length + 4 - tp) +
        (T * (Q + 2 * L + 4 * ops + 9) + 1))) := by
    unfold fwdTime; omega
  rw [hsplit] at hg
  have hinit : ((fwdM Hf A T ws).initialConfig x) =
      liftC noChs ((ML Hf A T ws).initialConfig x) := rfl
  rw [hinit, (agree Hf A T ws).transfer_det O' tp _ _ hprep ⟨_, rfl, by simp [IsZ, ctl0]⟩] at hg
  rw [finCfg_start] at hg
  have hws := lawO_ws Hf A T ws O' (fun _ => .empty) (Mw A ws |>.initialConfig x).tapes.inputPos
    (frameF T ((Mw A ws).initialConfig x) []) (frameP ((Mw A ws).initialConfig x) T) [] rfl rfl
    noChs t ((4 * T + 4 * (clockDigits kA T).length + 4 - tp) +
        (T * (Q + 2 * L + 4 * ops + 9) + 1))
  have hg2 := Eq.mp (congrArg (fun p => g ∈ p.support) hws) hg
  have hstart : (⟨(mkR (some (sSt Hf T ws (.inr A.initial) (fun _ => .empty)))
      ((Mw A ws).initialConfig x).tapes.inputPos
      (Function.update (frameF T ((Mw A ws).initialConfig x) []) .st (tapeOfList ws))
      (frameP ((Mw A ws).initialConfig x) T) []).tapes, noChs⟩ :
        Config (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin ops') x) =
      simF Hf A T ws (A.initialConfig x) (fun _ => .empty) ws T noChs := by
    unfold simF upR liftC
    refine Config.ext ?_ rfl
    refine Cfg.ext ?_ rfl ?_ ?_ rfl
    · simp [embA, mkR, Config.mapState, MultiTapeMachine.initialConfig, simS, toCtl]
    · funext i
      simp only [embA, mkR, Config.mapState, Cfg.mapState]
      generalize kind (kA := kA) (ops := ops) (m := m) i = tp
      rcases tp with j | o | o | _ | _ | j <;>
        simp [frameF, MultiTapeMachine.initialConfig]
    · funext i
      simp only [embA, mkR, Config.mapState, Cfg.mapState]
      generalize kind (kA := kA) (ops := ops) (m := m) i = tp
      rcases tp with j | o | o | _ | _ | j <;>
        simp [frameP, MultiTapeMachine.initialConfig]
  rw [hstart] at hg2
  have hgood : Good T L (fun p : σ × τ => InvS p.1) T (A.initialConfig x) (s₀, t)
      (fun _ => .empty) :=
    ⟨le_rfl, fun o => by simp [MultiTapeMachine.initialConfig],
      fun o => by simp [MultiTapeMachine.initialConfig],
      fun o => by simp [MultiTapeMachine.initialConfig], hs₀⟩
  have hpot : pot (A.initialConfig x) = 0 := by
    simp [pot, MultiTapeMachine.initialConfig]
  have := (lawO_sim Hf A T ws O' enc InvS L Q Oj hQ hH hInv T (A.initialConfig x) s₀ t _ hgood
    ((4 * T + 4 * (clockDigits kA T).length + 4 - tp) + (T * (Q + 2 * L + 4 * ops + 9) + 1))
    (by rw [hpot]; omega) noChs (fun _ => rfl)).1
  rw [henc] at this
  exact this g hg2

end HaltMain

/-- **The inlined machine with forwarding handlers halts within its clock**, under the
hypotheses of `runWith_fwdMachine`. -/
theorem halts_fwdMachine {τ : Type} {ops ops' m : ℕ} (Hf : Fin ops → FwdRoutine (m + 3) ops')
    (A : Machine ops) (ws : List Bool) (Q L : ℕ) {σ : Type}
    (O' : Fin ops' × List Bool → StateT τ PMF (List Bool)) (enc : σ → List Bool)
    (InvS : σ → Prop) (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool))
    (hQ : ∀ o, (Hf o).time ≤ Q)
    (hH : ∀ o b s, b.length ≤ A.time → InvS s → FwdRuns O' (Hf o) (layout b [] (enc s))
      (fun t => (Oj (o, b) (s, t)).map fun r => (layout b r.1 (enc r.2.1), r.2.2)))
    (hInv : ∀ o b s t, b.length ≤ A.time → InvS s → ∀ r ∈ (Oj (o, b) (s, t)).support,
      InvS r.2.1 ∧ r.1.length ≤ L)
    (s₀ : σ) (hs₀ : InvS s₀) (henc : enc s₀ = ws) (x : List Bool) (t : τ) :
    OutQ.Halts (fwdMachine Hf A ws Q L) O' x t :=
  OutQ.halts_ofPTMOps _ _ O' x t
    (halts_fwdM Hf A.machine A.time ws O' enc InvS L Q Oj hQ hH hInv s₀ hs₀ henc t)

end Foundations.InlineFwd

namespace Foundations.InSubmit

open SigabaNeo Cslib Turing Foundations.QFetch

variable {ops : ℕ}

/-- **The submitting machine on inputs of length at most `N`**, when `A` halts within its clock. -/
theorem runWith_submit_le (A : Machine ops) (N : ℕ) {σ : Type}
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (hx : x.length ≤ N)
    (s : σ)
    (hH : ∀ r ∈ (O (Fin.last ops, x) s).support,
      OutQ.Halts A (fun q => O (q.1.castSucc, q.2)) x r.2) :
    (submit A N).runWith O x s =
      (O (Fin.last ops, x) s).bind fun r =>
        A.runWith (fun q => O (q.1.castSucc, q.2)) x r.2 := by
  rw [submit, Machine.runWith_ofPTMOps, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map,
    subTime, show 2 * N + 3 + A.time = 2 * x.length + 3 + (A.time + 2 * (N - x.length)) by omega,
    law_prefix, PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [lawA_relab Sum.inr _ A.machine (subPTM A.machine) (fun q inp work ans bit => rfl) O,
    PMF.map_comp, OutQ.law_extend A _ x r.2 (hH r hr), OutQ.runWith_eq_map]
  rfl

/-- **The submitting machine halts** on inputs of length at most `N` when `A` halts. -/
theorem halts_submit_le (A : Machine ops) (N : ℕ) {σ : Type}
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (hx : x.length ≤ N)
    (s : σ)
    (hH : ∀ r ∈ (O (Fin.last ops, x) s).support,
      OutQ.Halts A (fun q => O (q.1.castSucc, q.2)) x r.2) :
    OutQ.Halts (submit A N) O x s := by
  refine OutQ.halts_ofPTMOps _ _ O x s fun g hg => ?_
  rw [subTime, show 2 * N + 3 + A.time = 2 * x.length + 3 + (A.time + 2 * (N - x.length)) by omega,
    law_prefix, PMF.mem_support_bind_iff] at hg
  obtain ⟨r, hr, hg⟩ := hg
  rw [lawA_relab Sum.inr _ A.machine (subPTM A.machine) (fun q inp work ans bit => rfl) O,
    OutQ.law_extend A _ x r.2 (hH r hr), PMF.mem_support_map_iff] at hg
  obtain ⟨f, hf, rfl⟩ := hg
  simp [embC, hH r hr f hf, Cfg.mapState]

end Foundations.InSubmit
