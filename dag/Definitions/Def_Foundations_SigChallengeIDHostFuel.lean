import Definitions.Def_Foundations_InlineForward

/-! # Reachable-state budgets for forwarding inlining
The simulation follows InlineForward's configuration induction. Its invariant
is indexed by the simulated machine's remaining steps, so each port clock
covers the states possible before another query.
-/
set_option maxHeartbeats 4000000
namespace Foundations.InlineFwd
open SigabaNeo SigabaNeo.Inline Cslib Turing MultiTapeMachine Foundations.Relay
variable {τ : Type}


section SimLaw
variable {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool) {x : List Bool}
  (O' : Fin ops' × List Bool → StateT τ PMF (List Bool)) {σ : Type}


theorem lawO_sim_fuel (enc : σ → List Bool) (InvS : ℕ → σ → Prop) (weaken : ∀ n s, InvS (n+1) s → InvS n s) (L Q : ℕ)
    (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool))
    (hQ : ∀ o, (Hf o).time ≤ Q)
    (hH : ∀ n o b s, b.length ≤ T → InvS (n+1) s → FwdRuns O' (Hf o) (layout b [] (enc s))
      (fun t => (Oj (o, b) (s, t)).map fun r => (layout b r.1 (enc r.2.1), r.2.2)))
    (hInv : ∀ n o b s t, b.length ≤ T → InvS (n+1) s → ∀ r ∈ (Oj (o, b) (s, t)).support,
      InvS n r.2.1 ∧ r.1.length ≤ L) :
    ∀ n (c : Config kA Bool SA (Fin ops) x) (s : σ) (t : τ) fl,
      Good T L (fun p : σ × τ => InvS n p.1) n c (s, t) fl →
      ∀ N, n * (Q + 2 * L + 4 * ops + 9) + pot c + 1 ≤ N →
      ∀ chs : Fin ops' → Channel Bool, (∀ e, (chs e).queryBuffer = []) →
      (∀ g ∈ (lawO (fwdM Hf A T ws) O' N (simF Hf A T ws c fl (enc s) n chs) t).support,
        g.1.tapes.state = none) ∧
      (lawO (fwdM Hf A T ws) O' N (simF Hf A T ws c fl (enc s) n chs) t).map projF =
        (lawA A Oj n c (s, t)).map projJ := by
  intro n
  induction n with
  | zero =>
    intro c s t fl hg N hN chs hchs
    unfold lawA
    rw [law_zero, PMF.pure_map]
    cases hc : c.tapes.state with
    | none =>
      rw [simF_halted Hf A T ws O' c hc, PMF.pure_map]
      refine ⟨fun g hg' => ?_, rfl⟩
      rw [PMF.mem_support_pure_iff] at hg'; subst hg'
      simp [simF, upR, liftC, Config.mapState, embA, mkR, hc]
    | some q =>
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hρ : (embA (H₀ Hf) T [] (ιA ws c) fl (enc s) 0).tapes.state =
          some (.inr ((.inr q, fl), none)) := by simp [embA, mkR, hc, simS]
      have hstep := lawO_upR_det Hf A T ws O' (embA (H₀ Hf) T [] (ιA ws c) fl (enc s) 0)
        ((.inr q, fl), none) hρ (by simp [IsG]) (mkAct 0 noop none none) (fun bit => by
          simp only [machine, simAct]
          rw [ite_eq_left (by
            simp only [embA, mkR_workTapeSymbols, kind_idx, frameF, frameP, Nat.cast_zero,
              zero_sub]
            rw [show tapeOfList (List.replicate T true) (-1) = none from tapeOfList_negSucc _ 0]
            simp)]) N' chs t
      unfold simF
      rw [hstep, lawO_halted _ _ _ _ _ (by
          simp [upR, liftC, Config.mapState, mkAct, Config.step, Turing.Action.apply]),
        PMF.pure_map]
      refine ⟨fun g hg' => by rw [PMF.mem_support_pure_iff] at hg'; subst hg'; rfl, ?_⟩
      simp [projF, projJ, upR, liftC, Config.mapState, embA, mkR, mkAct, Config.step]
  | succ n ih =>
    intro c s t fl hg N hN chs hchs
    cases hc : c.tapes.state with
    | none =>
      unfold lawA
      rw [simF_halted Hf A T ws O' c hc, law_halted _ _ _ _ _ hc, PMF.pure_map, PMF.pure_map]
      refine ⟨fun g hg' => ?_, rfl⟩
      rw [PMF.mem_support_pure_iff] at hg'; subst hg'
      simp [simF, upR, liftC, Config.mapState, embA, mkR, hc]
    | some q =>
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hlt : n < T := by have := hg.n_le; omega
      set ρ := embA (H₀ Hf) T [] (ιA ws c) fl (enc s) (n + 1) with hρdef
      have hρ : ρ.tapes.state = some (.inr ((.inr q, fl), none)) := by
        simp [hρdef, embA, mkR, hc, simS]
      have hinp : ρ.tapes.inputSymbol = c.tapes.inputSymbol := inputSymbol_congr rfl
      have hwork : (fun i => ρ.tapes.workTapeSymbols (Tape.work i).idx) =
          c.tapes.workTapeSymbols := by
        funext i; rw [hρdef, symbols_embA]; rfl
      have hans : (fun o => ρ.tapes.workTapeSymbols (Tape.ans o).idx) = c.answerSymbols := by
        funext o; simp only [hρdef, symbols_embA, frameF, frameP]; exact answer_read' _
      have hclock : ρ.tapes.workTapeSymbols
          (Tape.clock (kA := kA) (ops := ops) (m := m)).idx = some true := by
        rw [hρdef, symbols_embA]
        simp only [frameF, frameP, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rw [tapeOfList_ofNat]; simp [hlt]
      have hR := lawO_upR_succ Hf A T ws O' ρ ((.inr q, fl), none) hρ (by simp [IsG]) N' chs t
      have hA : lawA A Oj (n + 1) c (s, t) = (ProbComp.eval (ProbComp.uniform Bool)).bind
          fun bit => stepLaw A Oj n c (s, t)
            (A.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit) := by
        unfold lawA
        exact law_succ_live A Oj n c (s, t) hc
      -- each coin
      have hbit : ∀ bit,
          (∀ g ∈ (lawO (fwdM Hf A T ws) O' N' (upR Hf A T ws chs (stepC ρ
              ((machine (H₀ Hf) (Mw A ws) T []).tr (.inr ((.inr q, fl), none)) ρ.tapes.inputSymbol
                ρ.tapes.workTapeSymbols (fun e => e.elim0) bit))) t).support,
              g.1.tapes.state = none) ∧
          (lawO (fwdM Hf A T ws) O' N' (upR Hf A T ws chs (stepC ρ
              ((machine (H₀ Hf) (Mw A ws) T []).tr (.inr ((.inr q, fl), none)) ρ.tapes.inputSymbol
                ρ.tapes.workTapeSymbols (fun e => e.elim0) bit))) t).map projF =
            (stepLaw A Oj n c (s, t)
              (A.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit)).map
              projJ := by
        intro bit
        clear hR hA
        simp only [machine, simAct, hclock, ne_eq, not_true_eq_false, ite_false, hinp]
        rw [hwork, hans]
        simp only [Mw, wsM]
        cases hM : A.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
        | step act sy mv =>
          simp only [stepLaw, MultiTapeMachine.Action.mapState, stepR, stepC]
          have hemb' : ρ = mkR (some (simS (H₀ Hf) T [] (.inr q) fl))
              c.tapes.inputPos (frameF T (ιA ws c) (enc s)) (frameP (ιA ws c) (n + 1))
              c.tapes.output := by
            rw [hρdef]
            unfold embA
            rw [show (ιA ws c).tapes.state = some (.inr q) by simp [hc]]
            rfl
          have hfl' : newFl fl c.answerSymbols mv = newFl fl (fun o => tapeOfList
              (c.channels o).answer
              (if (c.channels o).answer = [] then 0 else (c.channels o).answerPos)) mv := by
            congr 1; funext o; exact (answer_read' _).symm
          have hconf : ∀ z, z = embA (H₀ Hf) T [] (ιA ws (c.step act sy mv))
              (newFl fl c.answerSymbols mv) (enc s) n →
              ((∀ g ∈ (lawO (fwdM Hf A T ws) O' N' (upR Hf A T ws chs z) t).support,
                g.1.tapes.state = none) ∧
              (lawO (fwdM Hf A T ws) O' N' (upR Hf A T ws chs z) t).map projF =
                (lawA A Oj n (c.step act sy mv) (s, t)).map projJ) := by
            rintro z rfl
            apply ih
            · refine ⟨by omega, fun o => ?_, fun o => ?_, ?_, weaken n s hg.inv⟩
              · have := hg.buf_le o
                simp only [Config.step, List.length_append]
                have : (sy o).toList.length ≤ 1 := by cases sy o <;> simp
                omega
              · simpa [Config.step] using hg.ans_le o
              · rw [hfl']; exact hg.flags.step act sy mv
            · have := pot_step c act sy mv
              nlinarith
            · exact fun e => hchs e
          refine hconf _ ?_
          rw [hemb']
          exact embA_step (H₀ Hf) T [] _ (ιA ws c) fl (fun o => (hg.flags o).1) (enc s) n
            { act with state := act.state.map Sum.inr } sy mv _
        | query op nx =>
          simp only [stepLaw, MultiTapeMachine.Action.mapState, stepR, stepC]
          set b := (c.channels op).queryBuffer with hb
          have hblen : b.length + (n + 1) ≤ T := hg.buf_le op
          have hcfg : ρ.step
              (mkAct 0 (mv1 .clock none (-1)) none
                (some (qS (H₀ Hf) T [] (.inr nx) fl op .cleanStart)))
              (fun _ => none) (fun _ => 0) =
              mkR (some (qS (H₀ Hf) T [] (.inr nx) fl op .cleanStart)) c.tapes.inputPos
                (frameF T (ιA ws c) (enc s)) (frameP (ιA ws c) n) c.tapes.output := by
            rw [hρdef]
            simp only [embA, ιA, Config.mapState_tapes_state, hc, Option.map_some, simS, step_mkR,
              wr_mv1, pos_mv1,
              moveInputPos_zero, Option.toList_none, List.append_nil, wr_none]
            congr 1
            · exact update_self_eq _ _
            · funext t
              by_cases ht : t = .clock
              · subst ht; simp [frameP]; ring
              · rw [Function.update_of_ne ht]
                rcases t with i | o | o | _ | _ | j <;> simp_all [frameP]
          rw [hcfg]
          obtain ⟨j, hj, hq⟩ := lawO_query Hf A T ws O' enc Oj s c fl n op nx hg.flags
            (hH n op b s (by omega) hg.inv)
          have hpot := pot_receive c op nx
          have hNj : j ≤ N' := by
            have := hQ op
            have := hg.ans_le op
            split_ifs at hj with ha <;> simp only [ha, ite_true, ite_false] at hpot <;>
              nlinarith [hpot []]
          obtain ⟨N'', rfl⟩ : ∃ N'', N' = j + N'' := ⟨N' - j, by omega⟩
          have hgood' : ∀ r ∈ (Oj (op, b) (s, t)).support,
              Good T L (fun p : σ × τ => InvS n p.1) n (c.receive op nx r.1) r.2
                (Function.update fl op (if r.1 = [] then .empty else .right)) ∧
              n * (Q + 2 * L + 4 * ops + 9) + pot (c.receive op nx r.1) + 1 ≤ N'' := by
            intro r hr
            obtain ⟨hinv, hlen⟩ := hInv n op b s t (by omega) hg.inv r hr
            have := hg.n_le
            refine ⟨⟨by omega, fun o => ?_, fun o => ?_, fun o => ?_, hinv⟩, ?_⟩
            · by_cases ho : o = op
              · subst ho; simp [Config.receive]; omega
              · have := hg.buf_le o
                simp [Config.receive, Function.update_of_ne ho]; omega
            · by_cases ho : o = op
              · subst ho; simpa [Config.receive] using hlen
              · simpa [Config.receive, Function.update_of_ne ho] using hg.ans_le o
            · by_cases ho : o = op
              · subst ho
                simp only [Config.receive, Function.update_self]
                refine ⟨by split_ifs with h <;> simp [h], fun ha hz => ?_⟩
                rw [tapeOfList_zero] at hz
                exact absurd (List.head?_eq_none_iff.mp hz) ha
              · simp only [Config.receive, Function.update_of_ne ho]
                exact hg.flags o
            · have h1 := hpot r.1
              have := hQ op
              have := hg.ans_le op
              split_ifs at hj with ha <;> simp only [ha, ite_true, ite_false] at h1 <;> nlinarith
          have hq' := hq N'' t (fun r => (lawA A Oj n (c.receive op nx r.1) r.2).map projJ)
            (fun r hr chs' hchs' => by
              have := ih (c.receive op nx r.1) r.2.1 r.2.2 _ (hgood' r hr).1 N'' (hgood' r hr).2
                chs' hchs'
              exact this) chs hchs
          refine ⟨hq'.1, ?_⟩
          rw [hq'.2, PMF.map_bind]
          rfl
      unfold simF
      rw [← hρdef, hR, hA]
      refine ⟨fun g hg' => ?_, ?_⟩
      · obtain ⟨bit, _, hg''⟩ := (PMF.mem_support_bind_iff _ _ _).mp hg'
        exact (hbit bit).1 g hg''
      · rw [PMF.map_bind, PMF.map_bind]
        congr 1
        funext bit
        exact (hbit bit).2


end SimLaw

section Main

variable {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool) {x : List Bool}
  (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))


theorem lawO_fwdM_fuel {σ : Type} (enc : σ → List Bool) (InvS : ℕ → σ → Prop) (weaken : ∀ n s, InvS (n+1) s → InvS n s) (L Q : ℕ)
    (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool))
    (hQ : ∀ o, (Hf o).time ≤ Q)
    (hH : ∀ n o b s, b.length ≤ T → InvS (n+1) s → FwdRuns O' (Hf o) (layout b [] (enc s))
      (fun t => (Oj (o, b) (s, t)).map fun r => (layout b r.1 (enc r.2.1), r.2.2)))
    (hInv : ∀ n o b s t, b.length ≤ T → InvS (n+1) s → ∀ r ∈ (Oj (o, b) (s, t)).support,
      InvS n r.2.1 ∧ r.1.length ≤ L)
    (s₀ : σ) (hs₀ : InvS T s₀) (henc : enc s₀ = ws) (t : τ) :
    (lawO (fwdM Hf A T ws) O'
        (fwdTime T (clockDigits kA T).length Q L ops ws.length)
        ((fwdM Hf A T ws).initialConfig x) t).map projF =
      (lawA A Oj T (A.initialConfig x) (s₀, t)).map projJ := by
  obtain ⟨tp, htp, hprep⟩ := lawLin_prep (x := x) (H₀ Hf) (Mw A ws) T
  have hsplit : fwdTime T (clockDigits kA T).length Q L ops ws.length =
      tp + ((2 * ws.length + 1) + ((4 * T + 4 * (clockDigits kA T).length + 4 - tp) +
        (T * (Q + 2 * L + 4 * ops + 9) + 1))) := by
    unfold fwdTime; omega
  rw [hsplit]
  have hinit : ((fwdM Hf A T ws).initialConfig x) =
      liftC noChs ((ML Hf A T ws).initialConfig x) := rfl
  rw [hinit, (agree Hf A T ws).transfer_det O' tp _ _ hprep ⟨_, rfl, by simp [IsZ, ctl0]⟩]
  rw [finCfg_start]
  have hws := lawO_ws Hf A T ws O' (fun _ => .empty) (Mw A ws |>.initialConfig x).tapes.inputPos
    (frameF T ((Mw A ws).initialConfig x) []) (frameP ((Mw A ws).initialConfig x) T) [] rfl rfl
    noChs t ((4 * T + 4 * (clockDigits kA T).length + 4 - tp) +
        (T * (Q + 2 * L + 4 * ops + 9) + 1))
  refine (congrArg (PMF.map projF) hws).trans ?_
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
  rw [hstart]
  have hgood : Good T L (fun p : σ × τ => InvS T p.1) T (A.initialConfig x) (s₀, t)
      (fun _ => .empty) :=
    ⟨le_rfl, fun o => by simp [MultiTapeMachine.initialConfig],
      fun o => by simp [MultiTapeMachine.initialConfig],
      fun o => by simp [MultiTapeMachine.initialConfig], hs₀⟩
  have hpot : pot (A.initialConfig x) = 0 := by
    simp [pot, MultiTapeMachine.initialConfig]
  have := (lawO_sim_fuel Hf A T ws O' enc InvS weaken L Q Oj hQ hH hInv T (A.initialConfig x) s₀ t _ hgood
    ((4 * T + 4 * (clockDigits kA T).length + 4 - tp) + (T * (Q + 2 * L + 4 * ops + 9) + 1))
    (by rw [hpot]; omega) noChs (fun _ => rfl)).2
  rw [henc] at this
  exact this


end Main

section Pack

variable {ops ops' m : ℕ} (Hf : Fin ops → FwdRoutine (m + 3) ops')


theorem runWith_fwdMachine_fuel (A : Machine ops) (ws : List Bool) (Q L : ℕ) {σ : Type}
    (O' : Fin ops' × List Bool → StateT τ PMF (List Bool)) (enc : σ → List Bool)
    (InvS : ℕ → σ → Prop) (weaken : ∀ n s, InvS (n+1) s → InvS n s) (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool))
    (hQ : ∀ o, (Hf o).time ≤ Q)
    (hH : ∀ n o b s, b.length ≤ A.time → InvS (n+1) s → FwdRuns O' (Hf o) (layout b [] (enc s))
      (fun t => (Oj (o, b) (s, t)).map fun r => (layout b r.1 (enc r.2.1), r.2.2)))
    (hInv : ∀ n o b s t, b.length ≤ A.time → InvS (n+1) s → ∀ r ∈ (Oj (o, b) (s, t)).support,
      InvS n r.2.1 ∧ r.1.length ≤ L)
    (s₀ : σ) (hs₀ : InvS A.time s₀) (henc : enc s₀ = ws) (x : List Bool) (t : τ) :
    (fwdMachine Hf A ws Q L).runWith O' x t =
      (A.runWith Oj x (s₀, t)).map fun r => (r.1, r.2.2) := by
  have h := lawO_fwdM_fuel Hf A.machine A.time ws O' enc InvS weaken L Q Oj hQ hH hInv s₀ hs₀ henc t (x := x)
  rw [fwdMachine, Machine.runWith_ofPTMOps, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map]
  unfold lawO at h
  refine h.trans ?_
  unfold Machine.runWith lawA
  rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl


end Pack

end Foundations.InlineFwd
