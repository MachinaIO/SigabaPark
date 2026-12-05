import Definitions.Def_Foundations_TidyRun
import Definitions.Def_Foundations_InlineRelay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryTake
import SigabaNeoStd.Machines.Inline.ProgRoutine
import SigabaNeoStd.Machines.Compose.Law

/-!
# Handler routines that run arbitrary machines, query the host, and compose

The inlining kits of the core (`Routine`, `Routine.RunsIn`) and of the DAG (`Relay.FwdRoutine`,
`Relay.FwdRuns`, `Def_Foundations_InlineRelay`) ask for handler routines with an explicit law on
their word tapes. This file builds such routines **compositionally**, at the level of
cslib-frontier's phase specification `RunsWords` (a machine started on words, with empty query
buffers, halts within a step bound on words, with an exact joint law of the words and of the
external oracle state):

* **Machine phase** (`machPhase M e`, `runsWords_machPhase`, `srunsMach`): an *arbitrary* closed
  machine `M`, known only by its run law `M.run` and its clock `M.time`, run on the word of tape
  `e (inW M)`, its output written on tape `e (outW M)`, every other tape it uses blank before and
  after. It is the tidy run `TidyRun.tidyP M` (`Def_Foundations_TidyRun`: `M` with shadowed work
  tapes and an exact clock, then clearing) with cslib-frontier's word redirection `onWords`,
  placed on the routine's tapes by an embedding `e`. Clock
  `machTime M = tidyTime M + M.time + 6 ≤ (5 · M.tapes + 8) (M.time + 1) + 10`; `2 · M.tapes + 3`
  tapes; `machStates M ≤ 20 · cost M ^ 2` states (`natCard_machPhase`, `machStates_le`).
* **Program phases** (`srunsProg`): the core's compiled framed tape programs
  (`Tape.XProg.compile_runsWordsT`, clock `timeBoundT p ℓ`, `card_state = size`).
* **Prefix phase** (`takePhase L e`, `srunsTake`): the first `L + 1` bits of a (possibly very long)
  word copied to another tape in `takeTime L = 3 L + 11` steps, independently of the word's length
  (a small deterministic machine `takeTM L` with `onWords`). It is what lets a routine inspect an
  arbitrary query in constant time.
* **Query phase** (`queryPhase op e`, `srunsQuery`): one query to the host's channel `op`, of the
  word `q` given as `frame q ++ 1^lim` on one tape, the first `lim` bits of the answer written on
  another (cslib-frontier's `queryTakePTM` with `onWords`), clock `queryTime |q| lim`.
* **Closed phases with the host's channels** (`liftOps`, `law_liftOps`, `runsWords_liftOps`,
  `SRuns.lift`): cslib-frontier's `ofClosed` keeps the law and the host's state.
* **Phases on stores and their composition** (`SRuns m t P F`: from every store `s` with `P s` the
  machine realizes the program `F s`, whose results are stores): `SRuns.seq` (sequencing,
  `MultiTapePTM.seq`, clocks add), `SRuns.branch` (cslib-frontier's `branch` on a blank tape,
  only the selected branch runs, `+1` step), `SRuns.mono`; `Supp` with `supp_sample`, `supp_map`,
  `supp_pure` to propagate preconditions.
* **Bridges to the inlining kits**: `runsIn_of_sruns` (a closed phase on stores is a `Routine`,
  `routineF`, with `RunsIn` and the law `(runWith noO (F s) ()).map Prod.fst`), `fwdRuns_of_sruns`
  (a phase with the host's channels is a `Relay.FwdRoutine`, `fwdF`, with `FwdRuns` and the joint
  law `runWith O' (F s)`); state counts `states_routineF`, `states_fwdF` (`Nat.card`).

Sequential compositions of the form *program ; machine ; program* (closed) and
*program ; query ; program* (with the host's channels) are spelled out in
`Def_Foundations_MachineRoutine_Seq` (`runsIn_seq3`, `fwdRuns_seq_query`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MRoutine

open SigabaNeo Cslib Turing MultiTapeMachine MultiTapeTM Foundations.TidyRun

/-! ### Bridges to the inlining kits -/

section Bridge

variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- A closed machine with a clock as a routine. -/
def toRoutine (m : MultiTapePTM k Bool S) (t : ℕ) : Routine k where
  State := S
  machine := m
  time := t

/-- The empty oracle. -/
def noO : Empty × List Bool → StateT Unit PMF (List Bool) := fun e => e.1.elim

/-- **A closed phase is a routine**: a closed `RunsWords` phase on the empty input, with no output,
halts within its step bound with the law of its words. -/
theorem runsIn_of_runsWords (m : MultiTapePTM k Bool S) (T t : ℕ) {α : Type}
    {ws₀ : Fin k → List Bool} {prog : ProbOracleComp (fun _ : Empty × List Bool => List Bool) α}
    {ws₁ : α → Fin k → List Bool}
    (h : m.RunsWords [] ws₀ [] t prog ws₁ (fun _ => [])) :
    (toRoutine m T).RunsIn t ws₀ ((ProbOracleComp.runWith noO prog ()).map fun r => ws₁ r.1) := by
  obtain ⟨hlaw, -⟩ := h Unit noO () ((toRoutine m T).startCfg ws₀) rfl (fun e => e.elim)
  have key : ((toRoutine m T).law t ((toRoutine m T).startCfg ws₀)).map (fun f => f.1.tapes) =
      ((ProbOracleComp.runWith noO prog ()).map fun r => ws₁ r.1).map
        (fun ws => wordsCfg [] none ws []) := by
    have := congrArg (PMF.map Prod.fst) hlaw
    simp only [PMF.map_comp] at this
    rw [PMF.map_comp]
    exact this
  refine ⟨fun f hf => ?_, ?_⟩
  · have hm : f.1.tapes ∈ (((ProbOracleComp.runWith noO prog ()).map fun r => ws₁ r.1).map
        (fun ws => wordsCfg [] none ws [])).support := by
      rw [← key]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨f, hf, rfl⟩
    obtain ⟨a, -, ha⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    rw [← ha]
    exact ⟨rfl, fun _ => rfl⟩
  · have := congrArg (PMF.map fun t : Cfg k Bool _ [] => t.workTapes) key
    rw [PMF.map_comp, PMF.map_comp] at this
    exact this

/-- A machine with the host's channels and a clock as a forwarding routine. -/
def toFwd {ops' : ℕ} (m : MultiTapePTM k Bool S (Fin ops')) (t : ℕ) : Relay.FwdRoutine k ops' where
  State := S
  machine := m
  time := t

/-- **A phase with the host's channels is a forwarding routine**: a `RunsWords` phase on the empty
input, with no output, realizes the joint law of its words and of the host's state. -/
theorem fwdRuns_of_runsWords {ops' : ℕ} {τ : Type}
    (O' : Fin ops' × List Bool → StateT τ PMF (List Bool)) (m : MultiTapePTM k Bool S (Fin ops'))
    (t : ℕ) {α : Type} {ws₀ : Fin k → List Bool}
    {prog : ProbOracleComp (fun _ : Fin ops' × List Bool => List Bool) α}
    {ws₁ : α → Fin k → List Bool}
    (h : m.RunsWords [] ws₀ [] t prog ws₁ (fun _ => [])) :
    Relay.FwdRuns O' (toFwd m t) ws₀
      (fun u => (ProbOracleComp.runWith O' prog u).map fun r => (ws₁ r.1, r.2)) := by
  intro chs hchs u
  let cfg : Config k Bool S (Fin ops') [] := ⟨wordsCfg [] (some m.initial) ws₀ [], chs⟩
  obtain ⟨hlaw, hbuf⟩ := h τ O' u cfg rfl hchs
  have hsupp : ∀ f ∈ (ProbOracleComp.runWith O' (m.runOracleConfigFrom t cfg) u).support,
      f.1.tapes.state = none ∧ (∀ i, f.1.tapes.workTapePos i = 0) ∧
        ∀ o, (f.1.channels o).queryBuffer = [] := by
    intro f hf
    have hm : (f.1.tapes, f.2) ∈ (PMF.map (fun x : Config k Bool S (Fin ops') [] × τ =>
        match x with | (final, s') => (final.tapes, s'))
        (ProbOracleComp.runWith O' (m.runOracleConfigFrom t cfg) u)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨f, hf, rfl⟩
    rw [hlaw] at hm
    obtain ⟨a, -, ha⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    have ht := congrArg Prod.fst ha
    simp only at ht
    rw [← ht]
    exact ⟨rfl, fun _ => rfl, hbuf f hf⟩
  have hmap : (ProbOracleComp.runWith O' (m.runOracleConfigFrom t cfg) u).map
      (fun f => (f.1.tapes.workTapes, f.2)) =
      ((ProbOracleComp.runWith O' prog u).map fun r => (ws₁ r.1, r.2)).map
        (fun r => (fun i => tapeOfList (r.1 i), r.2)) := by
    have := congrArg (PMF.map fun p : Cfg k Bool S [] × τ => (p.1.workTapes, p.2)) hlaw
    simp only [PMF.map_comp, Function.comp_def] at this ⊢
    exact this
  exact ⟨hsupp, hmap⟩

end Bridge

/-! ### Closed phases with the host's channels -/

section Lift

variable {k : ℕ} {S : Type} {ops' : ℕ} {x : List Bool}

/-- A closed machine run with the host's channels, which it never uses. -/
noncomputable abbrev liftOps (m : MultiTapePTM k Bool S) : MultiTapePTM k Bool S (Fin ops') :=
  MultiTapePTM.ofClosed m

/-- **The law of a lifted closed machine**: the closed run, the host's channels and state
untouched. -/
theorem law_liftOps {τ : Type} (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))
    (m : MultiTapePTM k Bool S) (chs : Fin ops' → Channel Bool) (u : τ) :
    ∀ (n : ℕ) (c : Config k Bool S Empty x),
      ProbOracleComp.runWith O' ((liftOps (ops' := ops') m).runOracleConfigFrom n ⟨c.tapes, chs⟩) u =
        (ProbOracleComp.runWith noO (m.runOracleConfigFrom n c) ()).map
          fun r => (⟨r.1.tapes, chs⟩, u)
  | 0, c => by rw [law_zero, law_zero, PMF.pure_map]
  | n + 1, c => by
    rcases hs : c.tapes.state with _ | q
    · rw [law_halted _ _ _ _ _ (by exact hs), law_halted _ _ _ _ _ hs, PMF.pure_map]
    · rw [law_succ_live _ _ n _ u (q := q) (by exact hs), law_succ_live _ _ n _ () hs, PMF.map_bind]
      congr 1 with bit : 1
      have hans : c.answerSymbols = Empty.elim := funext fun e => e.elim
      rw [hans]
      rcases h : m.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols Empty.elim bit with
        ⟨a, sy, mv⟩ | ⟨o, _⟩
      · have htr : (liftOps (ops' := ops') m).tr q
            (⟨c.tapes, chs⟩ : Config k Bool S (Fin ops') x).tapes.inputSymbol
            (⟨c.tapes, chs⟩ : Config k Bool S (Fin ops') x).tapes.workTapeSymbols
            (⟨c.tapes, chs⟩ : Config k Bool S (Fin ops') x).answerSymbols bit =
            .step a (fun _ => none) (fun _ => 0) := by
          simp only [liftOps, MultiTapePTM.ofClosed, h]
        rw [htr]
        simp only [stepLaw]
        have hc : (⟨c.tapes, chs⟩ : Config k Bool S (Fin ops') x).step a (fun _ => none)
            (fun _ => 0) = ⟨(c.step a sy mv).tapes, chs⟩ := by
          refine Config.ext rfl (funext fun o => ?_)
          simp [Config.step]
        rw [hc]
        exact law_liftOps O' m chs u n _
      · exact o.elim

/-- **A closed phase keeps its law with the host's channels** (for programs that only sample). -/
theorem runsWords_liftOps {α : Type} (m : MultiTapePTM k Bool S) {ws₀ : Fin k → List Bool}
    {out₀ : List Bool} {t : ℕ} {d : ProbComp α} {ws₁ : α → Fin k → List Bool}
    {emit : α → List Bool}
    (h : m.RunsWords x ws₀ out₀ t (ProbOracleComp.sample d) ws₁ emit) :
    (liftOps (ops' := ops') m).RunsWords x ws₀ out₀ t (ProbOracleComp.sample d) ws₁ emit := by
  intro τ O' u cfg htapes hbuf
  obtain ⟨hl, -⟩ := h Unit noO () ⟨cfg.tapes, fun e => e.elim⟩ htapes (fun e => e.elim)
  dsimp only
  rw [show cfg = ⟨(⟨cfg.tapes, fun e => e.elim⟩ : Config k Bool S Empty x).tapes, cfg.channels⟩
    from rfl, law_liftOps O' m cfg.channels u t]
  refine ⟨?_, fun f hf o => ?_⟩
  · have := congrArg (PMF.map fun p : Cfg k Bool S x × Unit => (p.1, u)) hl
    rw [ProbOracleComp.runWith_sample] at this ⊢
    simp only [PMF.map_comp, Function.comp_def] at this ⊢
    exact this
  · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
    exact hbuf o

end Lift

/-! ### The bounded prefix of a word -/

section Take

/-- The states of the prefix machine: moving right after `i` cells, or back `j` cells. -/
abbrev TakeState (L : ℕ) := Fin (L + 2) ⊕ Fin (L + 2)

instance (L : ℕ) : Finite (TakeState L) := inferInstanceAs (Finite (Fin (L + 2) ⊕ Fin (L + 2)))

/-- The transitions of the prefix machine. -/
def takeTr (L : ℕ) : TakeState L → Option Bool → (Fin 0 → Option Bool) →
    Turing.Action 0 Bool (TakeState L)
  | .inl i, none, _ => ⟨0, Fin.elim0, none, some (.inr i)⟩
  | .inl i, some b, _ =>
    if h : i.val < L + 1 then ⟨1, Fin.elim0, some b, some (.inl ⟨i.val + 1, by omega⟩)⟩
    else ⟨0, Fin.elim0, none, some (.inr i)⟩
  | .inr j, _, _ =>
    if h : j.val = 0 then ⟨0, Fin.elim0, none, none⟩
    else ⟨-1, Fin.elim0, none, some (.inr ⟨j.val - 1, by omega⟩)⟩

/-- **The prefix machine**: it outputs the first `L + 1` bits of its input (at most), and rewinds
its input head; `2 L + 4` steps on every input. -/
def takeTM (L : ℕ) : MultiTapeTM 0 Bool (TakeState L) := ofTr (.inl 0) (takeTr L)

/-- A configuration of the prefix machine. -/
def takeCfg {L : ℕ} (w : List Bool) (q : Option (TakeState L)) (p : ℕ) (hp : p < w.length + 2)
    (out : List Bool) : Cfg 0 Bool (TakeState L) w :=
  ⟨q, ⟨p, hp⟩, Fin.elim0, Fin.elim0, out⟩

theorem take_step {L : ℕ} (w : List Bool) (q : TakeState L) (p : ℕ) (hp : p < w.length + 2)
    (out : List Bool) :
    (takeTM L).step (takeCfg w (some q) p hp out) =
      (takeTr L q (takeCfg w (some q) p hp out).inputSymbol Fin.elim0).apply
        (takeCfg w (some q) p hp out) := by
  rw [MultiTapeTM.step_of_state rfl, takeTM, tr_ofTr]
  congr 2
  funext i; exact i.elim0

theorem take_runFrom_add {L : ℕ} (w : List Bool) (c : Cfg 0 Bool (TakeState L) w) (a b : ℕ) :
    (takeTM L).runFrom c (a + b) = (takeTM L).runFrom ((takeTM L).runFrom c a) b := by
  show (takeTM L).step^[a + b] c = (takeTM L).step^[b] ((takeTM L).step^[a] c)
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem take_runFrom_succ {L : ℕ} (w : List Bool) (c : Cfg 0 Bool (TakeState L) w) (t : ℕ) :
    (takeTM L).runFrom c (t + 1) = (takeTM L).runFrom ((takeTM L).step c) t := by
  show (takeTM L).step^[t + 1] c = (takeTM L).step^[t] ((takeTM L).step c)
  rw [Function.iterate_succ_apply]

/-- Moving right: after `i ≤ min |w| (L + 1)` steps, at cell `1 + i`, `w.take i` emitted. -/
theorem take_fwd {L : ℕ} (w : List Bool) :
    ∀ i (hi : i ≤ L + 1) (hw : i ≤ w.length),
      (takeTM L).runFrom (takeCfg w (some (.inl 0)) 1 (by omega) []) i =
        takeCfg w (some (.inl ⟨i, by omega⟩)) (1 + i) (by omega) (w.take i)
  | 0, _, _ => rfl
  | i + 1, hi, hw => by
    have ih := take_fwd w i (by omega : i ≤ L + 1) (by omega : i ≤ w.length)
    show (takeTM L).step^[i + 1] _ = _
    rw [Function.iterate_succ_apply']
    rw [show (takeTM L).step^[i] (takeCfg w (some (.inl 0)) 1 (by omega) []) = _ from ih,
      take_step]
    have hsym : (takeCfg (L := L) w (some (.inl ⟨i, by omega⟩)) (1 + i) (by omega)
        (w.take i)).inputSymbol = some w[i] := inputSymbolInner i rfl (by omega)
    rw [hsym]
    simp only [takeTr, show i < L + 1 by omega, ↓reduceDIte]
    apply Cfg.ext_zero_tapes
    · rfl
    · simp only [Turing.Action.apply_inputPos, takeCfg]
      apply Fin.ext
      have h := val_moveInputPos_eq (⟨1 + i, by omega⟩ : Fin (w.length + 2)) 1
      simp only [SignType.coe_one] at h
      simp only
      omega
    · simp only [Turing.Action.apply_output, takeCfg, Option.toList_some]
      rw [List.take_succ_eq_append_getElem (by omega)]

/-- Moving back from cell `1 + j`, then halting. -/
theorem take_bwd {L : ℕ} (w : List Bool) (out : List Bool) :
    ∀ j (hj : j ≤ L + 1) (hp : 1 + j < w.length + 2),
      (takeTM L).runFrom (takeCfg w (some (.inr ⟨j, by omega⟩)) (1 + j) hp out) (j + 1) =
        takeCfg w none 1 (by omega) out
  | 0, _, _ => by
    rw [take_runFrom_succ, take_step]
    simp only [takeTr, ↓reduceDIte]
    show Turing.Action.apply _ _ = _
    apply Cfg.ext_zero_tapes <;> simp [takeCfg]
  | j + 1, hj, hp => by
    rw [take_runFrom_succ, take_step]
    simp only [takeTr, show j + 1 ≠ 0 by omega, ↓reduceDIte]
    have h := take_bwd w out j (by omega : j ≤ L + 1) (by omega : 1 + j < w.length + 2)
    refine Eq.trans (congrArg (fun c => (takeTM L).runFrom c (j + 1)) ?_) h
    apply Cfg.ext_zero_tapes
    · rfl
    · simp only [Turing.Action.apply_inputPos, takeCfg]
      apply Fin.ext
      have h' := val_moveInputPos_eq (⟨1 + (j + 1), hp⟩ : Fin (w.length + 2)) (-1)
      simp only [SignType.coe_neg, SignType.coe_one] at h'
      simp only
      omega
    · simp [takeCfg]

/-- **The run of the prefix machine**: after `2 L + 4` steps it has halted with output
`w.take (L + 1)`, its input head back at the start. -/
theorem takeTM_runFrom (L : ℕ) (w : List Bool) :
    (takeTM L).runFrom (wordsCfg w (some (takeTM L).q₀) (fun _ => []) []) (2 * L + 4) =
      wordsCfg w none (fun _ => []) (w.take (L + 1)) := by
  have hq : (takeTM L).q₀ = .inl 0 := rfl
  have hstart : (wordsCfg w (some (.inl 0)) (fun _ => []) [] : Cfg 0 Bool (TakeState L) w) =
      takeCfg w (some (.inl 0)) 1 (by omega) [] := Cfg.ext_zero_tapes rfl rfl rfl
  rw [hq, hstart]
  have hend : takeCfg (L := L) w none 1 (by omega) (w.take (L + 1)) =
      wordsCfg w none (fun _ => []) (w.take (L + 1)) := Cfg.ext_zero_tapes rfl rfl rfl
  rw [← hend]
  set n := min w.length (L + 1) with hn
  have h1 := take_fwd (L := L) w n (by omega) (by omega)
  have hstep : (takeTM L).step (takeCfg w (some (.inl ⟨n, by omega⟩)) (1 + n) (by omega)
      (w.take n)) = takeCfg w (some (.inr ⟨n, by omega⟩)) (1 + n) (by omega) (w.take n) := by
    rw [take_step]
    by_cases hw : w.length ≤ L + 1
    · have hn' : n = w.length := by omega
      have hsym : (takeCfg (L := L) w (some (.inl ⟨n, by omega⟩)) (1 + n) (by omega)
          (w.take n)).inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inr (by simp [takeCfg]; omega))
      rw [hsym]
      apply Cfg.ext_zero_tapes <;> simp [takeTr, takeCfg]
    · have hn' : n = L + 1 := by omega
      have hsym : (takeCfg (L := L) w (some (.inl ⟨n, by omega⟩)) (1 + n) (by omega)
          (w.take n)).inputSymbol = some w[n] := inputSymbolInner n rfl (by omega)
      rw [hsym]
      apply Cfg.ext_zero_tapes <;> simp [takeTr, takeCfg, hn']
  have h2 := take_bwd (L := L) w (w.take n) n (by omega) (by omega)
  have hhalt : (takeTM L).runFrom (takeCfg w (some (.inl 0)) 1 (by omega) []) (n + 1 + (n + 1)) =
      takeCfg w none 1 (by omega) (w.take n) := by
    rw [show n + 1 + (n + 1) = n + (1 + (n + 1)) by omega, take_runFrom_add w _ n, h1,
      take_runFrom_add w _ 1, show (takeTM L).runFrom _ 1 = (takeTM L).step _ from rfl,
      hstep, h2]
  have htake : w.take n = w.take (L + 1) := by
    by_cases hw : w.length ≤ L + 1
    · rw [List.take_of_length_le (by omega), List.take_of_length_le hw]
    · rw [show n = L + 1 by omega]
  rw [runFrom_eq_of_halt _ _ (by omega : n + 1 + (n + 1) ≤ 2 * L + 4) (by rw [hhalt]; rfl),
    hhalt, htake]

/-- **The prefix machine computes `w.take (L + 1)` tidily.** -/
theorem takeTM_computes (L : ℕ) (w : List Bool) :
    (takeTM L).ComputesTidilyInTimeAndSpace w (w.take (L + 1)) (2 * L + 4) 0 := by
  rw [computesTidily_iff_runFrom]
  refine ⟨takeTM_runFrom L w, ?_⟩
  simp [MultiTapeNTM.RunPath.space]

/-- The tapes of a phase of a machine without work tapes: output `0`, input `1`, a mark `2`. -/
def tOut : Fin 3 := 0
/-- The input tape of a phase of a machine without work tapes. -/
def tIn : Fin 3 := 1

/-- **A tidy machine without work tapes on the words of a routine**: reading its input from tape
`e tIn` and writing its output on tape `e tOut` (blank before), with the mark tape `e 2` blank. -/
theorem runsWords_onWords0 {Op : Type} [DecidableEq Op] {S : Type} (tm : MultiTapePTM 0 Bool S Op)
    {w : List Bool} {time l : ℕ}
    {prog : ProbOracleComp (fun _ : Op × List Bool => List Bool) (List Bool)}
    (h : tm.ComputesTidily w time prog)
    (hl : ∀ (σ : Type) (O : Op × List Bool → StateT σ PMF (List Bool)) (s : σ) (w' : List Bool)
      (s' : σ), (w', s') ∈ (ProbOracleComp.runWith O prog s).support → w'.length ≤ l)
    {n : ℕ} (e : Fin 3 ↪ Fin n) (ws₀ : Fin n → List Bool) (hin : ws₀ (e tIn) = w)
    (hO : ws₀ (e tOut) = []) (hM : ws₀ (e 2) = []) (x out₀ : List Bool) :
    ((tm.onWords true).extendTapes e).RunsWords x ws₀ out₀ (time + l + 6) prog
      (fun w' => Function.update ws₀ (e tOut) w') (fun _ => []) := by
  have h1 := h.onWords_of_le (x := x) true hl out₀
  have hws : (fun j => ws₀ (e j)) =
      Function.update (fun _ => []) (Fin.natAdd (0 + 1) (0 : Fin 2) : Fin 3) w := by
    funext j
    fin_cases j
    · simpa [tOut] using hO
    · simpa [tIn] using hin
    · simpa using hM
  rw [← hws] at h1
  have h2 := MultiTapePTM.RunsWords.extendTapes (ws₀ := ws₀) e h1
  have heq : (fun (r : List Bool) (l : Fin n) => (partialInv e l).elim (ws₀ l)
      (Function.update (fun j => ws₀ (e j)) ((Fin.last 0).castAdd 2) r)) =
      fun w => Function.update ws₀ (e tOut) w := by
    funext r l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      rw [partialInv_embed]
      simp only [Option.elim_some]
      by_cases hjo : j = tOut
      · subst hjo
        rw [Function.update_self]
        simp [tOut]
      · rw [Function.update_of_ne (fun h => hjo (e.injective h))]
        rw [Function.update_of_ne (by simpa [tOut] using hjo)]
    · rw [partialInv_eq_none e hl, Function.update_of_ne (by rintro rfl; exact hl ⟨_, rfl⟩)]
      rfl
  rw [heq] at h2
  exact h2

/-- **The prefix phase**: the first `L + 1` bits of the word of tape `e tIn` (which may be long)
written on tape `e tOut`, in a number of steps independent of that word. -/
noncomputable def takePhase {Op : Type} [DecidableEq Op] (L : ℕ) {n : ℕ} (e : Fin 3 ↪ Fin n) :
    MultiTapePTM n Bool (MarkWorkState ⊕ (TakeState L ⊕ RewindWorkState) ⊕ MarkWorkState) Op :=
  ((MultiTapePTM.ofDeterministic (takeTM L) : MultiTapePTM 0 Bool (TakeState L) Op).onWords
    true).extendTapes e

/-- The clock of the prefix phase. -/
def takeTime (L : ℕ) : ℕ := 2 * L + 4 + (L + 1) + 6

theorem runsWords_takePhase {Op : Type} [DecidableEq Op] (L : ℕ) {n : ℕ} (e : Fin 3 ↪ Fin n)
    (ws₀ : Fin n → List Bool) (hO : ws₀ (e tOut) = []) (hM : ws₀ (e 2) = [])
    (x out₀ : List Bool) :
    (takePhase (Op := Op) L e).RunsWords x ws₀ out₀ (takeTime L)
      (pure ((ws₀ (e tIn)).take (L + 1))) (fun w => Function.update ws₀ (e tOut) w)
      (fun _ => []) :=
  runsWords_onWords0 _ (MultiTapePTM.ComputesTidily.of_deterministic (Operation := Op)
    (takeTM_computes L (ws₀ (e tIn)))) (fun σ O s w' s' hw => by
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hw
      have := congrArg Prod.fst hw
      simp only at this
      rw [this]
      exact List.length_take_le _ _) e ws₀ rfl hO hM x out₀

/-- **The query phase**: query the host's channel `op` with `q`, where tape `e tIn` holds
`frame q ++ 1^lim`, and write the first `lim` bits of the answer on tape `e tOut`. -/
noncomputable def queryPhase {Op : Type} [DecidableEq Op] (op : Op) {n : ℕ} (e : Fin 3 ↪ Fin n) :
    MultiTapePTM n Bool (MarkWorkState ⊕ ((MultiTapePTM.QueryTakeState ⊕ RewindState) ⊕ RewindWorkState) ⊕
      MarkWorkState) Op :=
  ((MultiTapePTM.queryTakePTM op).onWords true).extendTapes e

/-- The clock of the query phase. -/
def queryTime (lq lim : ℕ) : ℕ := 4 * lq + 2 * lim + 6 + lim + 6

theorem runsWords_queryPhase {Op : Type} [DecidableEq Op] (op : Op) {n : ℕ} (e : Fin 3 ↪ Fin n)
    (q : List Bool) (lim : ℕ) (ws₀ : Fin n → List Bool)
    (hin : ws₀ (e tIn) = MultiTapeTM.frame q ++ List.replicate lim true)
    (hO : ws₀ (e tOut) = []) (hM : ws₀ (e 2) = []) (x out₀ : List Bool) :
    (queryPhase op e).RunsWords x ws₀ out₀ (queryTime q.length lim)
      (List.take lim <$> ProbOracleComp.query (op, q)) (fun w => Function.update ws₀ (e tOut) w)
      (fun _ => []) := by
  refine runsWords_onWords0 _ (MultiTapePTM.computesTidily_queryTakePTM op q lim)
    (fun σ O s w' s' hw => ?_) e ws₀ ?_ hO hM x out₀
  · rw [ProbOracleComp.runWith_map] at hw
    obtain ⟨r, -, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    have := congrArg Prod.fst hr
    simp only [Prod.map_fst] at this
    rw [← this]
    exact List.length_take_le _ _
  · rw [hin]
    simp [encPair_apply, encBits_apply, encUnary_apply]

end Take

/-! ### The machine phase -/

section Mach

variable (M : Machine)

/-- The number of tapes of the machine phase. -/
abbrev mTapes : ℕ := M.tapes + M.tapes + 1 + 2

/-- The input tape of the machine phase. -/
def inW : Fin (mTapes M) := Fin.natAdd (M.tapes + M.tapes + 1) 0

/-- The output tape of the machine phase. -/
def outW : Fin (mTapes M) := (Fin.last (M.tapes + M.tapes)).castAdd 2

theorem inW_ne_outW : inW M ≠ outW M := by
  simp [inW, outW, Fin.ext_iff]

/-- The clock of the machine phase. -/
def machTime : ℕ := tidyTime M + M.time + 6

/-- **The machine phase**: `M` on the word of tape `e (inW M)`, its output written on tape
`e (outW M)`. -/
noncomputable def machPhase {n : ℕ} (e : Fin (mTapes M) ↪ Fin n) :
    MultiTapePTM n Bool (MarkWorkState ⊕
      ((CS M ⊕ (ClearListState (List.finRange M.tapes).length ⊕ RewindState)) ⊕
        RewindWorkState) ⊕ MarkWorkState) :=
  ((tidyP M).onWords true).extendTapes e

theorem length_le_of_sampleRun {Op σ : Type} (O : Op × List Bool → StateT σ PMF (List Bool))
    (s : σ) (w w' : List Bool) (s' : σ)
    (h : (w', s') ∈ (ProbOracleComp.runWith O (sampleRun M w) s).support) : w'.length ≤ M.time := by
  rw [runWith_sampleRun] at h
  obtain ⟨v, hv, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  have := congrArg Prod.fst he
  simp only at this
  subst this
  rw [Machine.run_eq_runWith M (fun e : Fin 0 × List Bool => e.1.elim0) w ()] at hv
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
  exact MultiTapePTM.length_output_runOracle_le _ _ _ _ _ _ _ hr

/-- **The law of the machine phase**: from words with `w` on tape `e (inW M)` and every other tape
of the phase blank, it halts within `machTime M` steps with `M`'s output (drawn from `M.run w`) on
tape `e (outW M)`, every other tape unchanged. -/
theorem runsWords_machPhase {n : ℕ} (e : Fin (mTapes M) ↪ Fin n) (ws₀ : Fin n → List Bool)
    (hblank : ∀ j, j ≠ inW M → ws₀ (e j) = []) (x out₀ : List Bool) :
    (machPhase M e).RunsWords x ws₀ out₀ (machTime M) (sampleRun M (ws₀ (e (inW M))))
      (fun w => Function.update ws₀ (e (outW M)) w) (fun _ => []) := by
  have h := (computesTidily_tidyP M (ws₀ (e (inW M)))).onWords_of_le (x := x) true
    (fun σ O s w' s' hw => length_le_of_sampleRun M O s _ w' s' hw) out₀
  have hws : (fun j => ws₀ (e j)) =
      Function.update (fun _ => []) (Fin.natAdd (M.tapes + M.tapes + 1) 0) (ws₀ (e (inW M))) := by
    funext j
    by_cases hj : j = inW M
    · subst hj; simp [inW]
    · rw [Function.update_of_ne (by simpa [inW] using hj)]
      exact hblank j hj
  rw [← hws] at h
  have h2 := MultiTapePTM.RunsWords.extendTapes (ws₀ := ws₀) e h
  have heq : (fun (r : List Bool) (l : Fin n) => (partialInv e l).elim (ws₀ l)
      (Function.update (fun j => ws₀ (e j)) ((Fin.last (M.tapes + M.tapes)).castAdd 2) r)) =
      fun w => Function.update ws₀ (e (outW M)) w := by
    funext r l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      rw [partialInv_embed]
      simp only [Option.elim_some]
      by_cases hjo : j = outW M
      · subst hjo
        rw [Function.update_self]
        simp [outW]
      · rw [Function.update_of_ne (fun h => hjo (e.injective h))]
        rw [Function.update_of_ne (by simpa [outW] using hjo)]
    · rw [partialInv_eq_none e hl, Function.update_of_ne (by rintro rfl; exact hl ⟨_, rfl⟩)]
      rfl
  rw [heq] at h2
  exact h2

end Mach

/-! ### Phases on stores and their composition -/

section Store

variable {n : ℕ} {Op : Type} [DecidableEq Op]

/-- **A phase on stores**: from every store `s` with `P s` (on the empty input, with no output) the
machine halts within `t` steps, the joint law of the new store and the host's state being that of
the program `F s`. -/
def SRuns {S : Type} (m : MultiTapePTM n Bool S Op) (t : ℕ) (P : (Fin n → List Bool) → Prop)
    (F : (Fin n → List Bool) →
      ProbOracleComp (fun _ : Op × List Bool => List Bool) (Fin n → List Bool)) : Prop :=
  ∀ s, P s → m.RunsWords [] s [] t (F s) id (fun _ => [])

/-- The possible results of a program. -/
def Supp {α : Type} (F : ProbOracleComp (fun _ : Op × List Bool => List Bool) α) (a : α) : Prop :=
  ∃ (σ : Type) (O : Op × List Bool → StateT σ PMF (List Bool)) (u u' : σ),
    (a, u') ∈ (ProbOracleComp.runWith O F u).support

theorem supp_sample {α : Type} {d : ProbComp α} {a : α}
    (h : Supp (Op := Op) (ProbOracleComp.sample d) a) : a ∈ (ProbComp.eval d).support := by
  obtain ⟨σ, O, u, u', h⟩ := h
  rw [ProbOracleComp.runWith_sample] at h
  obtain ⟨b, hb, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  cases he
  exact hb

theorem supp_map {α β : Type} {F : ProbOracleComp (fun _ : Op × List Bool => List Bool) α}
    {f : α → β} {b : β} (h : Supp (f <$> F) b) : ∃ a, Supp F a ∧ f a = b := by
  obtain ⟨σ, O, u, u', h⟩ := h
  rw [ProbOracleComp.runWith_map] at h
  obtain ⟨⟨a, u''⟩, ha, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp only [Prod.map, Prod.mk.injEq, id] at he
  exact ⟨a, ⟨σ, O, u, u'', ha⟩, he.1⟩

theorem supp_pure {α : Type} {a b : α} (h : Supp (Op := Op) (pure a) b) : b = a := by
  obtain ⟨σ, O, u, u', h⟩ := h
  rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at h
  exact (Prod.mk.inj h).1

theorem SRuns.mono {S : Type} {m : MultiTapePTM n Bool S Op} {t t' : ℕ} {P P'} {F}
    (h : SRuns m t P F) (ht : t ≤ t') (hP : ∀ s, P' s → P s) : SRuns m t' P' F :=
  fun s hs => (h s (hP s hs)).mono ht

/-- **Sequencing two phases on stores.** -/
theorem SRuns.seq {S₁ S₂ : Type} {m₁ : MultiTapePTM n Bool S₁ Op} {m₂ : MultiTapePTM n Bool S₂ Op}
    {t₁ t₂ : ℕ} {P Q : (Fin n → List Bool) → Prop} {F G}
    (h₁ : SRuns m₁ t₁ P F) (h₂ : SRuns m₂ t₂ Q G) (hPQ : ∀ s, P s → ∀ a, Supp (F s) a → Q a) :
    SRuns (m₁.seq m₂) (t₁ + t₂) P (fun s => F s >>= G) := by
  intro s hs
  have h := ((h₁ s hs).seq_bind (prog₂ := G) (ws₂ := fun _ => id) (emit₂ := fun _ _ => [])
    (fun a b hab => by simpa using hab)
    (fun a σ O u u' ha => by
      rw [List.append_nil]
      exact h₂ a (hPQ s hs a ⟨σ, O, u, u', ha⟩))).of_map Prod.snd id (fun _ => [])
  have heq : (Prod.snd <$> (F s >>= fun a => (fun b => (a, b)) <$> G a)) = F s >>= G := by
    simp only [map_bind, Functor.map_map, id_map']
  rw [heq] at h
  exact h

/-- **Branching on a blank tape.** -/
theorem SRuns.branch {S₁ S₂ : Type} {m₁ : MultiTapePTM n Bool S₁ Op}
    {m₂ : MultiTapePTM n Bool S₂ Op} {t : ℕ} {P₁ P₂ : (Fin n → List Bool) → Prop} {F G}
    (i : Fin n) (h₁ : SRuns m₁ t P₁ F) (h₂ : SRuns m₂ t P₂ G) :
    SRuns (MultiTapePTM.branch i m₁ m₂) (t + 1)
      (fun s => (s i ≠ [] → P₁ s) ∧ (s i = [] → P₂ s))
      (fun s => if s i = [] then G s else F s) := by
  intro s hs
  dsimp only
  by_cases hi : s i = []
  · rw [if_pos hi]
    exact MultiTapePTM.RunsWords.branch_nil i m₁ hi (h₂ s (hs.2 hi))
  · rw [if_neg hi]
    exact MultiTapePTM.RunsWords.branch_ne_nil i m₂ hi (h₁ s (hs.1 hi))

/-- A closed phase whose programs only sample keeps its law with the host's channels. -/
theorem SRuns.lift {ops' : ℕ} {S : Type} {m : MultiTapePTM n Bool S} {t : ℕ} {P}
    {d : (Fin n → List Bool) → ProbComp (Fin n → List Bool)}
    (h : SRuns m t P fun s => ProbOracleComp.sample (d s)) :
    SRuns (liftOps (ops' := ops') m) t P fun s => ProbOracleComp.sample (d s) :=
  fun s hs => runsWords_liftOps m (h s hs)

/-- **A compiled framed program is a phase on stores.** -/
theorem srunsProg {k : ℕ} (p : Tape.XProg k) (hp : p.WF) (ℓ : Fin k → ℕ) :
    SRuns (Tape.XProg.compile p) (Tape.XProg.timeBoundT p ℓ) (fun s => Tape.Fits s ℓ)
      fun s => ProbOracleComp.sample (Tape.XProg.denote p s) :=
  fun s hs => Tape.XProg.compile_runsWordsT p hp [] ℓ s [] hs

/-- **The machine phase is a phase on stores.** -/
theorem srunsMach (M : Machine) (e : Fin (mTapes M) ↪ Fin n) :
    SRuns (machPhase M e) (machTime M) (fun s => ∀ j, j ≠ inW M → s (e j) = [])
      fun s => ProbOracleComp.sample ((fun w => Function.update s (e (outW M)) w) <$>
        M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (s (e (inW M)))) := by
  intro s hs
  dsimp only
  rw [ProbOracleComp.sample_map]
  exact (runsWords_machPhase M e s hs [] []).of_map _ id (fun _ => [])

/-- **The prefix phase is a phase on stores.** -/
theorem srunsTake (L : ℕ) (e : Fin 3 ↪ Fin n) :
    SRuns (takePhase (Op := Op) L e) (takeTime L) (fun s => s (e tOut) = [] ∧ s (e 2) = [])
      fun s => pure (Function.update s (e tOut) ((s (e tIn)).take (L + 1))) := by
  intro s hs
  have h := runsWords_takePhase (Op := Op) L e s hs.1 hs.2 [] []
  have := h.of_map (fun w => Function.update s (e tOut) w) id (fun _ => [])
  simpa [map_pure] using this

/-- **The query phase is a phase on stores**, for queries of at most `B` bits given by `Q`. -/
theorem srunsQuery (op : Op) (e : Fin 3 ↪ Fin n) (lim B : ℕ) (Q : (Fin n → List Bool) → List Bool) :
    SRuns (queryPhase op e) (queryTime B lim)
      (fun s => s (e tIn) = MultiTapeTM.frame (Q s) ++ List.replicate lim true ∧
        (Q s).length ≤ B ∧ s (e tOut) = [] ∧ s (e 2) = [])
      fun s => (fun w => Function.update s (e tOut) (w.take lim)) <$>
        ProbOracleComp.query (op, Q s) := by
  intro s hs
  have h := (runsWords_queryPhase op e (Q s) lim s hs.1 hs.2.2.1 hs.2.2.2 [] []).mono
    (time' := queryTime B lim) (by unfold queryTime; have := hs.2.1; omega)
  have := h.of_map (fun w => Function.update s (e tOut) w) id (fun _ => [])
  simpa [Functor.map_map] using this

end Store

/-! ### Routines from phases on stores -/

section Routines

variable {n : ℕ} {S : Type} [Finite S]

/-- A closed machine with finitely many states and a clock as a routine. -/
noncomputable def routineF (m : MultiTapePTM n Bool S) (t : ℕ) : Routine n where
  State := S
  fintype := Fintype.ofFinite S
  decEq := Classical.decEq S
  machine := m
  time := t

theorem states_routineF (m : MultiTapePTM n Bool S) (t : ℕ) :
    (routineF m t).states = Nat.card S := by
  unfold Routine.states routineF
  exact Fintype.card_eq_nat_card

/-- **A closed phase on stores is a routine with `RunsIn`.** -/
theorem runsIn_of_sruns (m : MultiTapePTM n Bool S) (T t : ℕ) {P} {F}
    (h : SRuns m t P F) (s : Fin n → List Bool) (hs : P s) :
    (routineF m T).RunsIn t s ((ProbOracleComp.runWith noO (F s) ()).map Prod.fst) := by
  letI := Fintype.ofFinite S
  letI := Classical.decEq S
  have := runsIn_of_runsWords m T t (h s hs)
  exact this

/-- A machine with the host's channels, finitely many states and a clock as a forwarding
routine. -/
noncomputable def fwdF {ops' : ℕ} (m : MultiTapePTM n Bool S (Fin ops')) (t : ℕ) :
    Relay.FwdRoutine n ops' where
  State := S
  fintype := Fintype.ofFinite S
  decEq := Classical.decEq S
  machine := m
  time := t

theorem states_fwdF {ops' : ℕ} (m : MultiTapePTM n Bool S (Fin ops')) (t : ℕ) :
    Fintype.card (fwdF m t).State = Nat.card S := by
  unfold fwdF
  exact Fintype.card_eq_nat_card

/-- **A phase on stores with the host's channels is a forwarding routine with `FwdRuns`.** -/
theorem fwdRuns_of_sruns {ops' : ℕ} {τ : Type} (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))
    (m : MultiTapePTM n Bool S (Fin ops')) (t : ℕ) {P} {F} (h : SRuns m t P F)
    (s : Fin n → List Bool) (hs : P s) :
    Relay.FwdRuns O' (fwdF m t) s fun u => ProbOracleComp.runWith O' (F s) u := by
  letI := Fintype.ofFinite S
  letI := Classical.decEq S
  have := fwdRuns_of_runsWords O' m t (h s hs)
  have e : (fun u => PMF.map (fun r => (id r.1, r.2)) (ProbOracleComp.runWith O' (F s) u)) =
      fun u => ProbOracleComp.runWith O' (F s) u := funext fun u => PMF.map_id _
  rw [e] at this
  exact this

end Routines

/-! ### Numbers of states -/

section Card

theorem natCard_clearListState : ∀ n : ℕ, Nat.card (ClearListState n) = 4 * n + 1
  | 0 => by simp [ClearListState]
  | n + 1 => by
    haveI := instFiniteClearListState n
    rw [show ClearListState (n + 1) = (ClearShadowedState ⊕ ClearListState n) from rfl,
      Nat.card_sum, natCard_clearListState n, Nat.card_eq_fintype_card]
    have : Fintype.card ClearShadowedState = 4 := rfl
    omega

instance (M : Machine) : Finite (CS M ⊕ (ClearListState (List.finRange M.tapes).length ⊕
    RewindState)) := inferInstance

theorem natCard_tidyState (M : Machine) :
    Nat.card (CS M ⊕ (ClearListState (List.finRange M.tapes).length ⊕ RewindState)) =
      (1 + M.states * (M.time + 1)) + ((4 * M.tapes + 1) + 2) := by
  rw [Nat.card_sum, Nat.card_sum, natCard_clearListState, List.length_finRange,
    Nat.card_eq_fintype_card (α := CS M), Nat.card_eq_fintype_card (α := RewindState)]
  have : Fintype.card RewindState = 2 := rfl
  simp [CS, Fintype.card_option, Fintype.card_prod, this]
  ring

/-- The number of states of the machine phase. -/
def machStates (M : Machine) : ℕ := 2 + ((1 + M.states * (M.time + 1)) + (4 * M.tapes + 3) + 2) + 2

theorem natCard_machPhase (M : Machine) :
    Nat.card (MarkWorkState ⊕ ((CS M ⊕ (ClearListState (List.finRange M.tapes).length ⊕
      RewindState)) ⊕ RewindWorkState) ⊕ MarkWorkState) = machStates M := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, natCard_tidyState]
  simp only [Nat.card_eq_fintype_card]
  unfold machStates
  rfl

/-- The machine phase has at most `(M.states + 1)(M.time + 1) + 4 M.tapes + 10 ≤ 20 · cost M ^ 2`
states. -/
theorem machStates_le (M : Machine) : machStates M ≤ 20 * M.cost ^ 2 := by
  have h1 := M.one_le_cost
  have hs : M.states ≤ M.cost := by
    have : M.states ≤ M.descLen := by
      unfold Machine.descLen Machine.entryBits
      have : 1 ≤ 3 ^ M.tapes := Nat.one_le_pow _ _ (by norm_num)
      have : 1 ≤ 3 ^ (0 : ℕ) := le_refl _
      nlinarith [Nat.zero_le (6 * M.states * 3 ^ M.tapes * 3 ^ 0)]
    unfold Machine.cost; omega
  have ht : M.time ≤ M.cost := by unfold Machine.cost; omega
  have hk : M.tapes ≤ M.cost := by
    have : M.tapes ≤ M.descLen := by
      unfold Machine.descLen Machine.entryBits
      have hs1 : 1 ≤ M.states := Fin.pos M.machine.initial
      have : 1 ≤ 3 ^ M.tapes := Nat.one_le_pow _ _ (by norm_num)
      simp only [pow_zero, mul_one, mul_zero, add_zero]
      calc M.tapes ≤ 4 + 4 * M.tapes + Nat.size 0 + M.states.size := by omega
        _ ≤ 6 * M.states * 3 ^ M.tapes * (4 + 4 * M.tapes + Nat.size 0 + M.states.size) :=
          Nat.le_mul_of_pos_left _ (by positivity)
    unfold Machine.cost; omega
  unfold machStates
  have h2 : M.states * (M.time + 1) ≤ M.cost * (M.cost + 1) := Nat.mul_le_mul hs (by omega)
  nlinarith

theorem natCard_takePhase (L : ℕ) :
    Nat.card (MarkWorkState ⊕ (TakeState L ⊕ RewindWorkState) ⊕ MarkWorkState) = 2 * L + 10 := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  have : Fintype.card MarkWorkState = 2 := rfl
  have : Fintype.card RewindWorkState = 2 := rfl
  omega

theorem natCard_queryPhase :
    Nat.card (MarkWorkState ⊕ ((MultiTapePTM.QueryTakeState ⊕ RewindState) ⊕ RewindWorkState) ⊕
      MarkWorkState) = 12 := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum]
  have hq : Nat.card MultiTapePTM.QueryTakeState = 4 := by
    have := Nat.card_eq_of_bijective (fun i : Fin 4 => ([.marker, .bit, .submit, .copyReply] :
      List MultiTapePTM.QueryTakeState)[i]) ⟨?_, ?_⟩
    · rw [← this]; simp
    · intro a b h; fin_cases a <;> fin_cases b <;> simp_all
    · intro q; cases q
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  rw [hq]
  simp only [Nat.card_eq_fintype_card]
  rfl

end Card

end Foundations.MRoutine
