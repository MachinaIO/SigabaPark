import Definitions.Def_Foundations_InlineRelay
import SigabaNeoStd.Machines.Inline.LinCost
import SigabaNeoStd.Machines.Inline.InitFix

/-!
# Inlining forwarding handlers into a machine that keeps oracle channels

The core's inlining kit (`SigabaNeoStd.Machines.Inline`, `Machine.inlineOracleLin`) answers the
queries of an oracle machine `A : Machine ops` by **closed** handler routines and yields a machine
without channels. Textbook reductions (Lamport, ElGamal, CPA from a PRF, hybrids) need instead a
machine `B : Machine ops'` that answers each query of `A` by a routine which may itself **query
`B`'s own challenger**. This file builds that machine and proves its law and a linear cost bound,
closing `Foundations.Relay.inlineForward_exists` (the interface `FwdRoutine`/`FwdRuns` is in
`Def_Foundations_InlineRelay`).

## The machine (`fwdM Hf A T ws`, `fwdMachine Hf A ws Q L`)

The tapes are those of the core's inlined machine (`Inline.Tape`: `A`'s work tapes, a query and an
answer tape per channel of `A`, a unary clock, the handler-state tape `st`, `m` scratch tapes),
and `B` keeps the `ops'` channels of the host. The control states are those of the core's
`Inline.machineLin` for the stand-in routines `H₀ Hf` (`standIn`: the states of each forwarding
routine plus a sink) and the simulated machine `Mw A ws` (`A` with `2 |ws| + 1` extra states):

1. the core's digit-counter preparation writes the clock of `T = A.time` cells;
2. `wsAct`: `2 |ws| + 1` straight-line steps write the initial handler state `ws` on `st`;
3. the core's simulation of `A`, with its query phases (erase the old answer, rewind the query),
   except that the **handler phase runs the forwarding routine `Hf o` with the host's channels**
   (`hStep`: its channel writes, answer-head moves and queries are those of `B`), then the core's
   phase that erases the query and resumes `A`.

## Proof technique

* `Agree`, `Agree.transfer`, `Agree.transfer_det`: a machine with channels that performs, on a set
  `G` of states, the instructions of a channel-free machine `M1` runs as `M1` as long as `M1`
  (which, off `G`, halts or falls into an absorbing sink `Z`) ends live off `Z`. With `G` the
  states other than the writing and handler states (`IsG`), and `Z` the sink of the stand-ins
  (`IsZ`), `bridge` turns every deterministic phase lemma of the core (`lawR_clean`,
  `lawR_rewind`, `lawR_eraseQuery`, `lawLin_prep`) into one for `fwdM`, with any channels and any
  oracle state.
* `law_simExitO`, `lawO_embHf_one`, `lawO_handler`: the handler phase is the forwarding routine's
  run against the host's oracle (`FwdRuns`), then the exit configuration.
* `lawO_query`: a query of `A` is, in law (output and host state), a draw from the joint oracle
  followed by the continuation, **whatever the host's channels** (the routine leaves them in an
  unspecified state with empty query buffers; `FwdRuns` holds for all such channel states).
* `lawO_sim`: the simulation induction (as the core's `lawR_embA'`), `lawO_ws` the writing phase,
  `lawO_fwdM` the whole run.

## Main results

* **`runWith_fwdMachine`**: for every host oracle `O'` (state `τ`) and joint oracle `Oj` (state
  `σ × τ`) realized by the routines on encoded states satisfying `InvS` (`FwdRuns` for queries of
  at most `A.time` bits, `Oj` keeping `InvS` with answers of at most `L` bits), every `s₀` with
  `InvS s₀`, `enc s₀ = ws`, every input `x` and `t`:
  `(fwdMachine Hf A ws Q L).runWith O' x t = (A.runWith Oj x (s₀, t)).map fun r => (r.1, r.2.2)`.
* **`cost_fwdMachine_le`**: `cost ≤ (fwdFactor0 Hf Q L |ws| * wsFactor |ws|) * A.cost`, where
  `fwdFactor0 Hf Q L l = chanFactor ops' * linFactor (H₀ Hf) Q L + (2 l + 1)` depends only on the
  routines' state counts, `ops`, `ops'`, `m`, `Q`, `L` and `l` (via the core's
  `Machine.cost_inlineOracleLin_le`; `chanFactor ops' = 3 ^ ops' (1 + 4 ops' + size ops')`
  accounts for the host's channels in the transition table).

A fixed input word `w₀` for `A` is obtained with the core's `Machine.fixInput` (see the solution of
`Foundations.Relay.inlineForward_exists`).
-/

set_option linter.unusedSectionVars false

variable {τ : Type}

namespace Foundations.InlineFwd

open SigabaNeo SigabaNeo.Inline Cslib Turing MultiTapeMachine Foundations.Relay

/-! ### Transfer of run laws from a channel-free machine -/

section Transfer

variable {k : ℕ} {S O : Type} [DecidableEq O] {x : List Bool}

/-- An instruction of a channel-free machine, as an instruction that leaves the channels alone. -/
def liftA : MultiTapeMachine.Action k Bool S (Fin 0) → MultiTapeMachine.Action k Bool S O
  | .step a _ _ => .step a (fun _ => none) (fun _ => 0)
  | .query e _ => e.elim0

/-- A channel-free configuration with the channels `chs`. -/
def liftC (chs : O → Channel Bool) (c : Config k Bool S (Fin 0) x) : Config k Bool S O x :=
  ⟨c.tapes, chs⟩

@[simp] theorem liftC_tapes (chs : O → Channel Bool) (c : Config k Bool S (Fin 0) x) :
    (liftC chs c).tapes = c.tapes := rfl

@[simp] theorem liftC_channels (chs : O → Channel Bool) (c : Config k Bool S (Fin 0) x) :
    (liftC chs c).channels = chs := rfl

theorem liftC_step (chs : O → Channel Bool) (c : Config k Bool S (Fin 0) x)
    (a : Turing.Action k Bool S) (sy : Fin 0 → Option Bool) (mv : Fin 0 → SignType) :
    (liftC chs c).step a (fun _ => none) (fun _ => 0) = liftC chs (c.step a sy mv) := by
  refine Config.ext rfl (funext fun o => ?_)
  simp only [liftC, Config.step]
  ext <;> simp

variable (M1 : MultiTapePTM k Bool S (Fin 0)) (M2 : MultiTapePTM k Bool S O)
  (O' : O × List Bool → StateT τ PMF (List Bool))

/-- The run law of a machine with channels against the oracle `O'`. -/
noncomputable def lawO (N : ℕ) (cfg : Config k Bool S O x) (s : τ) :
    PMF (Config k Bool S O x × τ) :=
  ProbOracleComp.runWith O' (M2.runOracleConfigFrom N cfg) s

/-- **Agreement of a machine with channels with a channel-free one**: on the states `G` the
machine `M2` performs the instructions of `M1` (leaving its channels alone); off `G`, `M1`
halts or enters the set `Z`, which lies off `G` (so `M1` never leaves `Z` except by halting). -/
structure Agree (G Z : S → Prop) : Prop where
  agree : ∀ q, G q → ∀ inp work ans bit,
    M2.tr q inp work ans bit = liftA (M1.tr q inp work (fun e => e.elim0) bit)
  out : ∀ q, ¬ G q → ∀ inp work ans bit, ∃ a sy mv,
    M1.tr q inp work ans bit = .step a sy mv ∧ ∀ q', a.state = some q' → Z q'
  zg : ∀ q, Z q → ¬ G q

theorem mem_support_uniform_bool (b : Bool) :
    b ∈ (ProbComp.eval (ProbComp.uniform Bool)).support := by
  rw [ProbComp.eval_uniform, PMF.mem_support_iff, Probability.PMF.uniformOfFintype_apply]
  simp

variable {M1 M2}

/-- From a halted configuration or a state of `Z`, `M1` stays halted or in `Z`. -/
theorem Agree.zinv {G Z : S → Prop} (hA : Agree M1 M2 G Z) :
    ∀ t (c : Config k Bool S (Fin 0) x),
      (c.tapes.state = none ∨ ∃ q, c.tapes.state = some q ∧ Z q) →
      ∀ f ∈ (lawM M1 t c).support, f.1.tapes.state = none ∨ ∃ q, f.1.tapes.state = some q ∧ Z q := by
  intro t
  induction t with
  | zero =>
    intro c hc f hf
    unfold lawM at hf
    rw [law_zero, PMF.mem_support_pure_iff] at hf
    subst hf; exact hc
  | succ t ih =>
    intro c hc f hf
    unfold lawM at hf
    cases hs : c.tapes.state with
    | none =>
      rw [law_halted _ _ _ _ _ hs, PMF.mem_support_pure_iff] at hf
      subst hf; exact Or.inl hs
    | some q =>
      have hZ : Z q := by
        rcases hc with h | ⟨q', h, hq'⟩
        · rw [hs] at h; cases h
        · rw [hs] at h; cases h; exact hq'
      rw [law_succ_live _ _ _ _ _ hs] at hf
      obtain ⟨bit, -, hf⟩ := (PMF.mem_support_bind_iff _ _ _).mp hf
      obtain ⟨a, sy, mv, htr, hst⟩ := hA.out q (hA.zg q hZ) c.tapes.inputSymbol
        c.tapes.workTapeSymbols c.answerSymbols bit
      rw [htr] at hf
      refine ih _ ?_ f hf
      cases ha : a.state with
      | none => left; simp [Config.step, Turing.Action.apply, ha]
      | some q' => right; exact ⟨q', by simp [Config.step, Turing.Action.apply, ha], hst q' ha⟩

/-- **The transfer**: if every configuration `M1` may be in after `t` steps is live and off `Z`,
then `M2` (with any channels and oracle state) runs, for `t` steps, as `M1`. -/
theorem Agree.transfer {G Z : S → Prop} (hA : Agree M1 M2 G Z) :
    ∀ t (c : Config k Bool S (Fin 0) x) (chs : O → Channel Bool) (s : τ),
      (∀ f ∈ (lawM M1 t c).support, ∃ q, f.1.tapes.state = some q ∧ ¬ Z q) →
      lawO M2 O' t (liftC chs c) s = (lawM M1 t c).map (fun f => (liftC chs f.1, s)) := by
  intro t
  induction t with
  | zero =>
    intro c chs s _
    unfold lawO lawM
    rw [law_zero, law_zero, PMF.pure_map]
  | succ t ih =>
    intro c chs s hlive
    cases hs : c.tapes.state with
    | none =>
      exfalso
      have : (c, ()) ∈ (lawM M1 (t + 1) c).support := by
        unfold lawM; rw [law_halted _ _ _ _ _ hs]; simp
      obtain ⟨q, hq, -⟩ := hlive _ this
      rw [hs] at hq; cases hq
    | some q =>
      by_cases hG : G q
      · have hans : c.answerSymbols = fun e => e.elim0 := funext fun e => e.elim0
        unfold lawO lawM
        rw [law_succ_live _ _ _ _ _ (q := q) (by simpa using hs),
          law_succ_live _ _ _ _ _ hs, PMF.map_bind]
        congr 1 with bit : 1
        rw [hA.agree q hG]
        simp only [liftC_tapes]
        rw [hans]
        have hsupp : ∀ f ∈ (stepLaw M1 (fun e : Fin 0 × List Bool => e.1.elim0) t c ()
            (M1.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols (fun e => e.elim0) bit)).support,
            f ∈ (lawM M1 (t + 1) c).support := by
          intro f hf
          unfold lawM
          rw [law_succ_live _ _ _ _ _ hs, hans]
          exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨bit, mem_support_uniform_bool bit, hf⟩
        revert hsupp
        cases M1.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols (fun e => e.elim0) bit with
        | step a sy mv =>
          intro hsupp
          simp only [liftA, stepLaw]
          rw [liftC_step chs c a sy mv]
          exact ih _ chs s (fun f hf => hlive f (hsupp f hf))
        | query e _ => exact e.elim0
      · exfalso
        obtain ⟨f, hf⟩ := (lawM M1 (t + 1) c).support_nonempty
        obtain ⟨q', hq', hZ⟩ := hlive f hf
        unfold lawM at hf
        rw [law_succ_live _ _ _ _ _ hs] at hf
        obtain ⟨bit, -, hf⟩ := (PMF.mem_support_bind_iff _ _ _).mp hf
        obtain ⟨a, sy, mv, htr, hst⟩ := hA.out q hG c.tapes.inputSymbol
          c.tapes.workTapeSymbols c.answerSymbols bit
        rw [htr] at hf
        have := hA.zinv t _ (by
          cases ha : a.state with
          | none => left; simp [Config.step, Turing.Action.apply, ha]
          | some q'' => right; exact ⟨q'', by simp [Config.step, Turing.Action.apply, ha],
              hst q'' ha⟩) f hf
        rcases this with h | ⟨q'', h, hz⟩
        · rw [hq'] at h; cases h
        · rw [hq'] at h; cases h; exact hZ hz

/-- The transfer in the form of the phase lemmas: when `M1` goes, in `j` steps, deterministically
to a live configuration off `Z`, so does `M2`. -/
theorem Agree.transfer_det {G Z : S → Prop} (hA : Agree M1 M2 G Z) (j : ℕ)
    (c c' : Config k Bool S (Fin 0) x) (h : ∀ N, lawM M1 (j + N) c = lawM M1 N c')
    (hc' : ∃ q, c'.tapes.state = some q ∧ ¬ Z q) (N : ℕ) (chs : O → Channel Bool) (s : τ) :
    lawO M2 O' (j + N) (liftC chs c) s = lawO M2 O' N (liftC chs c') s := by
  have h0 : lawM M1 j c = PMF.pure (c', ()) := by
    have := h 0
    unfold lawM at this ⊢
    rw [law_zero] at this
    exact this
  have ht := hA.transfer O' j c chs s (by
    intro f hf
    rw [h0, PMF.mem_support_pure_iff] at hf
    subst hf; exact hc')
  unfold lawO at ht ⊢
  rw [law_add, ht, h0, PMF.pure_map, PMF.pure_bind]

end Transfer

/-! ### The machine -/

section Machine

/-- **The stand-in** of a forwarding routine: a closed routine with the states of the routine and
one more (`none`), which it enters at once and never leaves. It is only used to name the states
of the inlined machine through the core's `Inline.machine`. -/
def standIn {k ops' : ℕ} (Hf : FwdRoutine k ops') : Routine k where
  State := Option Hf.State
  machine := ⟨some Hf.machine.initial, fun _ _ _ _ _ =>
    .step ⟨0, fun _ => (none, 0), none, some none⟩ (fun e => e.elim) (fun e => e.elim)⟩
  time := Hf.time

/-- The simulated machine with a first phase of `l + 1` extra states (from which it halts): the
states in which the inlined machine writes the initial handler state. -/
def wsM {kA ops : ℕ} {SA : Type} (A : MultiTapePTM kA Bool SA (Fin ops)) (l : ℕ) :
    MultiTapePTM kA Bool (Fin (l + 1) ⊕ SA) (Fin ops) where
  initial := .inl 0
  tr q inp work ans := fun bit => match q with
    | .inl _ => .step ⟨0, fun _ => (none, 0), none, none⟩ (fun _ => none) (fun _ => 0)
    | .inr a => (A.tr a inp work ans bit).mapState Sum.inr

/-- The stand-in routines. -/
abbrev H₀ {ops ops' m : ℕ} (Hf : Fin ops → FwdRoutine (m + 3) ops') : Fin ops → Routine (m + 3) :=
  fun o => standIn (Hf o)

/-- The control states of the inlined machine. -/
abbrev FState (kA : ℕ) (SA : Type) {ops ops' m : ℕ} (Hf : Fin ops → FwdRoutine (m + 3) ops')
    (T : ℕ) (ws : List Bool) : Type :=
  LState (Fin (2 * ws.length + 1) ⊕ SA) (H₀ Hf) (clockDigits kA T).length

variable {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool)


/-- The simulated machine of the core. -/
abbrev Mw : MultiTapePTM kA Bool (Fin (2 * ws.length + 1) ⊕ SA) (Fin ops) :=
  wsM A (2 * ws.length)


/-- The core's channel-free machine with the same states. -/
abbrev ML : MultiTapePTM (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin 0) :=
  machineLin (H₀ Hf) (Mw A ws) T

/-- A simulation state. -/
abbrev sSt (q : Fin (2 * ws.length + 1) ⊕ SA) (fl : Fin ops → AFlag) :
    FState kA SA Hf T ws := .inr ((q, fl), none)

/-- A state of the handler phase of channel `o`. -/
abbrev hSt (q : Fin (2 * ws.length + 1) ⊕ SA) (fl : Fin ops → AFlag) (o : Fin ops)
    (h : Option (Hf o).State) : FState kA SA Hf T ws := .inr ((q, fl), some ⟨o, .inr h⟩)

/-- A state of a query phase of channel `o`. -/
abbrev qSt (q : Fin (2 * ws.length + 1) ⊕ SA) (fl : Fin ops → AFlag) (o : Fin ops) (ph : QStep) :
    FState kA SA Hf T ws := .inr ((q, fl), some ⟨o, .inl ph⟩)

/-- Instruction `i` of the writing of the initial handler state `ws` on `st` (write, then rewind),
then the start of the simulation of `A`. -/
def wsAct (fl : Fin ops → AFlag) (i : Fin (2 * ws.length + 1)) :
    Turing.Action (nTapes kA ops m) Bool (FState kA SA Hf T ws) :=
  if h : i.val < ws.length then
    mkAct 0 (mv1 .st (some (some ws[i.val])) 1) none
      (some (sSt Hf T ws (.inl ⟨i.val + 1, by omega⟩) fl))
  else if h' : i.val < 2 * ws.length then
    mkAct 0 (mv1 .st none (-1)) none (some (sSt Hf T ws (.inl ⟨i.val + 1, by omega⟩) fl))
  else mkAct 0 noop none (some (sSt Hf T ws (.inr A.initial) fl))

/-- The tape actions of a handler instruction. -/
def hWf (o : Fin ops) {S : Type} (a : Turing.Action (m + 3) Bool S) :
    Tape kA ops m → Option (Option Bool) × SignType :=
  fun t => match hPre o t with
    | some j => a.workTapes j
    | none => (none, 0)

/-- A step of the forwarding handler of `o`, with the host's channels; when it halts, the query is
erased. -/
def hStep (q : Fin (2 * ws.length + 1) ⊕ SA) (fl : Fin ops → AFlag) (o : Fin ops)
    (h : (Hf o).State) (work : Fin (nTapes kA ops m) → Option Bool)
    (ans : Fin ops' → Option Bool) (bit : Bool) :
    MultiTapeMachine.Action (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin ops') :=
  match (Hf o).machine.tr h none (fun j => work (hTape o j).idx) ans bit with
  | .step a sy mv => .step (mkAct 0 (hWf o a) none
      (some (match a.state with
        | none => qSt Hf T ws q fl o .qToEnd
        | some h' => hSt Hf T ws q fl o (some h')))) sy mv
  | .query e nx => .query e (hSt Hf T ws q fl o (some nx))

/-- **The inlined machine with forwarding handlers.** -/
def fwdM : MultiTapePTM (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin ops') where
  initial := (ML Hf A T ws).initial
  tr q inp work ans := fun bit => match q with
    | .inl j => liftA ((ML Hf A T ws).tr (.inl j) inp work (fun e => e.elim0) bit)
    | .inr ((q', fl), none) => match q' with
      | .inl i => .step (wsAct Hf A T ws fl i) (fun _ => none) (fun _ => 0)
      | .inr a => liftA ((ML Hf A T ws).tr (.inr ((.inr a, fl), none)) inp work
          (fun e => e.elim0) bit)
    | .inr ((q', fl), some ⟨o, .inl ph⟩) =>
      liftA ((ML Hf A T ws).tr (.inr ((q', fl), some ⟨o, .inl ph⟩)) inp work
        (fun e => e.elim0) bit)
    | .inr ((q', fl), some ⟨o, .inr none⟩) =>
      liftA ((ML Hf A T ws).tr (.inr ((q', fl), some ⟨o, .inr none⟩)) inp work
        (fun e => e.elim0) bit)
    | .inr ((q', fl), some ⟨o, .inr (some h)⟩) => hStep Hf T ws q' fl o h work ans bit

/-- The states where the inlined machine runs as the core's machine. -/
def IsG : FState kA SA Hf T ws → Prop
  | .inl _ => True
  | .inr ((.inl _, _), none) => False
  | .inr ((.inr _, _), none) => True
  | .inr ((_, _), some ⟨_, .inl _⟩) => True
  | .inr ((_, _), some ⟨_, .inr _⟩) => False

/-- The sink of the stand-in routines. -/
def IsZ : FState kA SA Hf T ws → Prop
  | .inl _ => False
  | .inr ((_, _), none) => False
  | .inr ((_, _), some ⟨_, .inl _⟩) => False
  | .inr ((_, _), some ⟨_, .inr none⟩) => True
  | .inr ((_, _), some ⟨_, .inr (some _)⟩) => False

theorem agree : Agree (ML Hf A T ws) (fwdM Hf A T ws) (IsG Hf T ws) (IsZ Hf T ws) where
  agree q hq inp work ans bit := by
    rcases q with (j | ph) | ⟨⟨(i | a), fl⟩, _ | ⟨o, ph | (_ | h)⟩⟩ <;>
      first | rfl | (simp [IsG] at hq)
  out q hq inp work ans bit := by
    rcases q with (j | ph) | ⟨⟨(i | a), fl⟩, _ | ⟨o, ph | (_ | h)⟩⟩ <;>
      first
      | (exfalso; apply hq; simp [IsG]; done)
      | (simp only [ML, machineLin, simM, machine, simAct]
         split_ifs
         · exact ⟨_, _, _, rfl, by simp [mkAct]⟩
         · exact ⟨_, _, _, rfl, by simp [mkAct, Mw, wsM]⟩)
      | (simp only [ML, machineLin, simM, machine, hAct]
         exact ⟨_, _, _, rfl, by simp [mkAct, toCtl, IsZ, hS]⟩)
  zg q hz := by
    rcases q with (j | ph) | ⟨⟨(i | a), fl⟩, _ | ⟨o, ph | (_ | h)⟩⟩ <;> simp_all [IsZ, IsG]

end Machine

/-! ### From the core's machine to the inlined machine -/

section Bridge

theorem pmf_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f) {p q : PMF α}
    (h : p.map f = q.map f) : p = q := by
  ext a
  have key : ∀ r : PMF α, (r.map f) (f a) = r a := by
    intro r
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro b hb
      rw [ite_eq_right (fun h' => hb (hf h').symm)]
  rw [← key p, ← key q, h]

theorem config_mapState_injective {k : ℕ} {S S' O : Type} {x : List Bool} {e : S → S'}
    (he : Function.Injective e) :
    Function.Injective (fun c : Config k Bool S O x => c.mapState e) := by
  intro a b h
  have h1 := congrArg (fun c : Config k Bool S' O x => c.tapes) h
  have h2 := congrArg (fun c : Config k Bool S' O x => c.channels) h
  simp only [Config.mapState] at h1 h2
  refine Config.ext ?_ h2
  have hs := congrArg Cfg.state h1
  have hi := congrArg Cfg.inputPos h1
  have hw := congrArg Cfg.workTapes h1
  have hp := congrArg Cfg.workTapePos h1
  have ho := congrArg Cfg.output h1
  simp only [Cfg.mapState] at hs hi hw hp ho
  exact Cfg.ext (Option.map_injective he hs) hi hw hp ho

theorem config_mapState_comp {k : ℕ} {S S' S'' O : Type} {x : List Bool} (f : S → S')
    (g : S' → S'') (c : Config k Bool S O x) :
    (c.mapState f).mapState g = c.mapState (g ∘ f) := by
  refine Config.ext ?_ rfl
  simp only [Config.mapState, Cfg.mapState, Option.map_map]

variable {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool) {x : List Bool}

/-- The control states of the core's machine. -/
abbrev RSt (SA : Type) (Hf : Fin ops → FwdRoutine (m + 3) ops') (T : ℕ) (ws : List Bool) : Type :=
  RState (Fin (2 * ws.length + 1) ⊕ SA) (H₀ Hf) T []

/-- From the states of the core's machine to those of the inlined machine. -/
abbrev toF : RSt SA Hf T ws → FState kA SA Hf T ws :=
  Sum.inr ∘ toCtl (H₀ Hf) (Mw A ws) T []

/-- **The configuration of the inlined machine** for a configuration of the core's machine, with
the host's channels `chs`. -/
def upR (chs : Fin ops' → Channel Bool)
    (ρ : Config (nTapes kA ops m) Bool (RSt SA Hf T ws) (Fin 0) x) :
    Config (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin ops') x :=
  liftC chs (ρ.mapState (toF Hf A T ws))

/-- The configurations of the core's machine in simulation states. -/
def InCtl (ρ : Config (nTapes kA ops m) Bool (RSt SA Hf T ws) (Fin 0) x) : Prop :=
  ∀ r, ρ.tapes.state = some r → ∃ c, r = .inr c

theorem upR_eq (chs : Fin ops' → Channel Bool)
    (ρ : Config (nTapes kA ops m) Bool (RSt SA Hf T ws) (Fin 0) x) :
    upR Hf A T ws chs ρ =
      liftC chs ((ρ.mapState (toCtl (H₀ Hf) (Mw A ws) T [])).mapState Sum.inr) := by
  unfold upR
  rw [config_mapState_comp]

theorem mapState_toCtl_inr (ρ : Config (nTapes kA ops m) Bool (RSt SA Hf T ws) (Fin 0) x)
    (hρ : InCtl Hf T ws ρ) :
    (ρ.mapState (toCtl (H₀ Hf) (Mw A ws) T [])).mapState Sum.inr = ρ := by
  rw [config_mapState_comp]
  rcases ρ with ⟨⟨st, ip, wt, wp, out⟩, chs⟩
  refine Config.ext ?_ (funext fun e => e.elim0)
  simp only [Config.mapState, Cfg.mapState]
  congr 1
  cases st with
  | none => rfl
  | some r =>
    obtain ⟨c, rfl⟩ := hρ r rfl
    rfl

/-- **Bridge**: a deterministic phase lemma of the core's machine (`Inline.lawR`) between
simulation configurations, ending in a live configuration off the sink, holds for the inlined
machine with any channels and oracle state. -/
theorem bridge (O' : Fin ops' × List Bool → StateT τ PMF (List Bool)) (j : ℕ)
    (ρ₁ ρ₂ : Config (nTapes kA ops m) Bool (RSt SA Hf T ws) (Fin 0) x)
    (h₁ : InCtl Hf T ws ρ₁) (h₂ : InCtl Hf T ws ρ₂)
    (h : ∀ N, lawR (H₀ Hf) (Mw A ws) T [] (j + N) ρ₁ = lawR (H₀ Hf) (Mw A ws) T [] N ρ₂)
    (hlive : ∃ q, ρ₂.tapes.state = some (.inr q) ∧ ¬ IsZ (kA := kA) Hf T ws (.inr q))
    (N : ℕ) (chs : Fin ops' → Channel Bool) (t : τ) :
    lawO (fwdM Hf A T ws) O' (j + N) (upR Hf A T ws chs ρ₁) t =
      lawO (fwdM Hf A T ws) O' N (upR Hf A T ws chs ρ₂) t := by
  set κ₁ := ρ₁.mapState (toCtl (H₀ Hf) (Mw A ws) T [])
  set κ₂ := ρ₂.mapState (toCtl (H₀ Hf) (Mw A ws) T [])
  have e₁ := mapState_toCtl_inr Hf A T ws ρ₁ h₁
  have e₂ := mapState_toCtl_inr Hf A T ws ρ₂ h₂
  rw [upR_eq Hf A T ws chs ρ₁, upR_eq Hf A T ws chs ρ₂]
  have hinj : Function.Injective (fun r : Config (nTapes kA ops m) Bool
      (Ctl (Fin (2 * ws.length + 1) ⊕ SA) (H₀ Hf)) (Fin 0) x × Unit =>
      (r.1.mapState (Sum.inr : _ → RSt SA Hf T ws), r.2)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (config_mapState_injective Sum.inr_injective hab.1) rfl
  have hsim : ∀ N, lawM (simM (H₀ Hf) (Mw A ws) T []) (j + N) κ₁ =
      lawM (simM (H₀ Hf) (Mw A ws) T []) N κ₂ := by
    intro N
    apply pmf_map_inj hinj
    rw [← lawR_mapState_inr, ← lawR_mapState_inr, e₁, e₂]
    exact h N
  have hML : ∀ N, lawM (ML Hf A T ws) (j + N) (κ₁.mapState Sum.inr) =
      lawM (ML Hf A T ws) N (κ₂.mapState Sum.inr) := by
    intro N
    rw [lawM_mapState (simM (H₀ Hf) (Mw A ws) T []) (ML Hf A T ws) Sum.inr
        (fun _ _ _ _ _ => rfl),
      lawM_mapState (simM (H₀ Hf) (Mw A ws) T []) (ML Hf A T ws) Sum.inr
        (fun _ _ _ _ _ => rfl), hsim N]
  refine (agree Hf A T ws).transfer_det O' j _ _ hML ?_ N chs t
  obtain ⟨q, hq, hz⟩ := hlive
  refine ⟨.inr q, ?_, hz⟩
  simp [κ₂, Config.mapState, hq, toCtl]

/-- The successor of a channel-free configuration under a channel-free instruction. -/
def stepC {k : ℕ} {S : Type} (ρ : Config k Bool S (Fin 0) x) :
    MultiTapeMachine.Action k Bool S (Fin 0) → Config k Bool S (Fin 0) x
  | .step a sy mv => ρ.step a sy mv
  | .query e _ => e.elim0

/-- **One step of the inlined machine in a state where it runs as the core's machine.** -/
theorem lawO_upR_succ (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))
    (ρ : Config (nTapes kA ops m) Bool (RSt SA Hf T ws) (Fin 0) x)
    (cq : Ctl (Fin (2 * ws.length + 1) ⊕ SA) (H₀ Hf)) (hq : ρ.tapes.state = some (.inr cq))
    (hG : IsG (kA := kA) Hf T ws (.inr cq)) (N : ℕ) (chs : Fin ops' → Channel Bool) (t : τ) :
    lawO (fwdM Hf A T ws) O' (N + 1) (upR Hf A T ws chs ρ) t =
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun bit =>
        lawO (fwdM Hf A T ws) O' N (upR Hf A T ws chs (stepC ρ
          ((machine (H₀ Hf) (Mw A ws) T []).tr (.inr cq) ρ.tapes.inputSymbol
            ρ.tapes.workTapeSymbols (fun e => e.elim0) bit))) t := by
  unfold lawO
  rw [law_succ_live _ _ _ _ _ (q := (.inr cq : FState kA SA Hf T ws))
    (by simp [upR, liftC, Config.mapState, hq, toCtl])]
  congr 1 with bit : 1
  rw [(agree Hf A T ws).agree _ hG]
  show stepLaw _ _ N _ t (liftA ((((machine (H₀ Hf) (Mw A ws) T []).tr (.inr cq)
    ρ.tapes.inputSymbol ρ.tapes.workTapeSymbols (fun e => e.elim0) bit).mapState
      (toCtl (H₀ Hf) (Mw A ws) T [])).mapState Sum.inr)) = _
  cases (machine (H₀ Hf) (Mw A ws) T []).tr (.inr cq) ρ.tapes.inputSymbol ρ.tapes.workTapeSymbols
    (fun e => e.elim0) bit with
  | step a sy mv =>
    simp only [MultiTapeMachine.Action.mapState, liftA, stepLaw, stepC, Option.map_map]
    unfold upR
    rw [liftC_step chs _ _ sy mv]
    rfl
  | query e _ => exact e.elim0

/-- A deterministic step of the inlined machine in a state where it runs as the core's machine. -/
theorem lawO_upR_det (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))
    (ρ : Config (nTapes kA ops m) Bool (RSt SA Hf T ws) (Fin 0) x)
    (cq : Ctl (Fin (2 * ws.length + 1) ⊕ SA) (H₀ Hf)) (hq : ρ.tapes.state = some (.inr cq))
    (hG : IsG (kA := kA) Hf T ws (.inr cq)) (a : Turing.Action (nTapes kA ops m) Bool (RSt SA Hf T ws))
    (htr : ∀ bit, (machine (H₀ Hf) (Mw A ws) T []).tr (.inr cq) ρ.tapes.inputSymbol
      ρ.tapes.workTapeSymbols (fun e => e.elim0) bit = stepR a)
    (N : ℕ) (chs : Fin ops' → Channel Bool) (t : τ) :
    lawO (fwdM Hf A T ws) O' (N + 1) (upR Hf A T ws chs ρ) t =
      lawO (fwdM Hf A T ws) O' N (upR Hf A T ws chs (ρ.step a (fun _ => none) (fun _ => 0))) t := by
  rw [lawO_upR_succ Hf A T ws O' ρ cq hq hG]
  simp only [htr, stepR, stepC]
  exact PMF.bind_const _ _

end Bridge

/-! ### Simulation with an exit, with an oracle -/

section SimExitO

variable {kS kB : ℕ} {SS SB OB σ : Type} [DecidableEq OB] {xS xB : List Bool}
  (src : MultiTapePTM kS Bool SS OB) (tgt : MultiTapePTM kB Bool SB OB)
  (oracle : OB × List Bool → StateT σ PMF (List Bool))
  (emb exit : Config kS Bool SS OB xS → Config kB Bool SB OB xB)

/-- The target configuration for a source configuration: the simulation while the source is live,
the exit once it has halted. -/
def simOrExitO (c : Config kS Bool SS OB xS) : Config kB Bool SB OB xB :=
  if c.tapes.state = none then exit c else emb c

/-- **Simulation with an exit**, source and target sharing the oracle. -/
theorem law_simExitO
    (hstep : ∀ c : Config kS Bool SS OB xS, c.tapes.state ≠ none → ∀ s : σ,
      ProbOracleComp.runWith oracle (tgt.runOracleConfigFrom 1 (emb c)) s =
        (ProbOracleComp.runWith oracle (src.runOracleConfigFrom 1 c) s).map
          (fun r => (simOrExitO emb exit r.1, r.2)))
    (t : ℕ) (n : ℕ) (c : Config kS Bool SS OB xS) (s : σ)
    (hhalt : ∀ f ∈ (ProbOracleComp.runWith oracle (src.runOracleConfigFrom n c) s).support,
      f.1.tapes.state = none)
    (hgood : ∀ f ∈ (ProbOracleComp.runWith oracle (src.runOracleConfigFrom n c) s).support,
      ∀ g ∈ (ProbOracleComp.runWith oracle (tgt.runOracleConfigFrom t (exit f.1)) f.2).support,
        g.1.tapes.state = none) :
    ProbOracleComp.runWith oracle (tgt.runOracleConfigFrom (n + t) (simOrExitO emb exit c)) s =
      (ProbOracleComp.runWith oracle (src.runOracleConfigFrom n c) s).bind
        (fun f => ProbOracleComp.runWith oracle (tgt.runOracleConfigFrom t (exit f.1)) f.2) := by
  induction n generalizing c s with
  | zero =>
    rw [law_zero] at hhalt hgood ⊢
    have hc : c.tapes.state = none := hhalt (c, s) (by simp)
    simp [simOrExitO, hc]
  | succ n ih =>
    by_cases hc : c.tapes.state = none
    · rw [law_halted _ _ _ _ _ hc] at hgood ⊢
      simp only [simOrExitO, hc, ite_true, PMF.pure_bind]
      rw [show n + 1 + t = t + (n + 1) by omega,
        law_add_of_halted tgt oracle t (n + 1) (exit c) s
          (fun g hg => hgood (c, s) (by simp) g hg)]
    · rw [show n + 1 = 1 + n by omega] at hhalt hgood ⊢
      rw [law_add src oracle 1 n] at hhalt hgood
      rw [law_add src oracle 1 n]
      simp only [simOrExitO, hc, ite_false]
      rw [show 1 + n + t = 1 + (n + t) by omega, law_add tgt oracle 1 (n + t), hstep c hc s,
        PMF.bind_map, PMF.bind_bind]
      apply Probability.PMF.bind_congr_on_support
      rintro ⟨c', s'⟩ hc'
      simp only [Function.comp_apply]
      apply ih c' s'
      · intro f hf
        exact hhalt f ((PMF.mem_support_bind_iff _ _ _).mpr ⟨(c', s'), hc', hf⟩)
      · intro f hf
        exact hgood f ((PMF.mem_support_bind_iff _ _ _).mpr ⟨(c', s'), hc', hf⟩)

end SimExitO

/-! ### The handler phase -/

section Handler

variable {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool) {x : List Bool}
  (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))
  (q : Fin (2 * ws.length + 1) ⊕ SA) (fl : Fin ops → AFlag) (o : Fin ops)
  (ip : Fin (x.length + 2)) (F : Tape kA ops m → ℤ → Option Bool) (P : Tape kA ops m → ℤ)
  (out : List Bool)

/-- The inlined machine while the forwarding handler of `o` runs: the handler's tapes on those of
`o` (`withH`), the handler's channels as the host's channels. -/
def embHf (c : Config (m + 3) Bool (Hf o).State (Fin ops') []) :
    Config (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin ops') x :=
  ⟨(mkR (c.tapes.state.map fun h => hSt Hf T ws q fl o (some h)) ip
    (withH o F c.tapes.workTapes) (withHP o P c.tapes.workTapePos) out).tapes, c.channels⟩

/-- The inlined machine once the handler has halted. -/
def exitHf (c : Config (m + 3) Bool (Hf o).State (Fin ops') []) :
    Config (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin ops') x :=
  ⟨(mkR (some (qSt Hf T ws q fl o .qToEnd)) ip
    (withH o F c.tapes.workTapes) (withHP o P c.tapes.workTapePos) out).tapes, c.channels⟩

/-- One step of the forwarding handler is one step of the inlined machine, with the same channels
and oracle. -/
theorem lawO_embHf_one (c : Config (m + 3) Bool (Hf o).State (Fin ops') [])
    (hc : c.tapes.state ≠ none) (s : τ) :
    lawO (fwdM Hf A T ws) O' 1 (embHf Hf T ws q fl o ip F P out c) s =
      (ProbOracleComp.runWith O' ((Hf o).machine.runOracleConfigFrom 1 c) s).map
        (fun r => (simOrExitO (embHf Hf T ws q fl o ip F P out)
          (exitHf Hf T ws q fl o ip F P out) r.1, r.2)) := by
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.mp hc
  unfold lawO
  rw [law_succ_live _ _ 0 _ s (q := hSt Hf T ws q fl o (some h)) (by simp [embHf, mkR, hh]),
    law_succ_live _ _ 0 _ s hh, PMF.map_bind]
  congr 1 with bit : 1
  have hsym : (fun j => (embHf Hf T ws q fl o ip F P out c).tapes.workTapeSymbols
      (hTape o j).idx) = c.tapes.workTapeSymbols := by
    funext j
    simp [embHf, mkR, withH, withHP, Cfg.workTapeSymbols]
  have hinp : c.tapes.inputSymbol = none := inputSymbol_nil _
  have hans : (embHf Hf T ws q fl o ip F P out (x := x) c).answerSymbols = c.answerSymbols := rfl
  show stepLaw _ _ 0 _ s (hStep Hf T ws q fl o h _ _ bit) = _
  simp only [hStep]
  rw [hsym, hans, hinp]
  cases hH : (Hf o).machine.tr h none c.tapes.workTapeSymbols c.answerSymbols bit with
  | step a sy mv =>
    simp only [stepLaw, law_zero, PMF.pure_map]
    congr 2
    have hF : (fun t => wr (withH o F c.tapes.workTapes t) (withHP o P c.tapes.workTapePos t)
        (hWf o a t).1) = withH o F (c.step a sy mv).tapes.workTapes := by
      funext t
      simp only [withH, withHP, hWf]
      cases hp : hPre o t with
      | none => rfl
      | some j =>
        simp only [Config.step, Turing.Action.apply]
        cases (a.workTapes j).1 <;> rfl
    have hP : (fun t => withHP o P c.tapes.workTapePos t + ((hWf o a t).2 : ℤ)) =
        withHP o P (c.step a sy mv).tapes.workTapePos := by
      funext t
      simp only [withHP, hWf]
      cases hp : hPre o t with
      | none => simp
      | some j => rfl
    have htp := congrArg Config.tapes (step_mkR (x := x) (S := FState kA SA Hf T ws)
      ((c.tapes.state.map fun h => hSt Hf T ws q fl o (some h)))
      ip (withH o F c.tapes.workTapes) (withHP o P c.tapes.workTapePos) out 0 (hWf o a) none
      (some (match a.state with
        | none => qSt Hf T ws q fl o .qToEnd
        | some h' => hSt Hf T ws q fl o (some h'))))
    cases hs : a.state with
    | none =>
      have : (c.step a sy mv).tapes.state = none := by simp [Config.step, hs]
      simp only [simOrExitO, this, ite_true, exitHf]
      refine Config.ext ?_ rfl
      simp only [hs] at htp
      refine htp.trans ?_
      rw [hF, hP]
      simp
    | some h' =>
      have : (c.step a sy mv).tapes.state = some h' := by simp [Config.step, hs]
      simp only [simOrExitO, this, reduceCtorEq, ite_false, embHf, Option.map_some]
      refine Config.ext ?_ rfl
      simp only [hs] at htp
      refine htp.trans ?_
      rw [hF, hP]
      simp
  | query e nx =>
    simp only [stepLaw, law_zero, PMF.map_bind, PMF.pure_map]
    congr 1 with r : 1

/-- **The handler phase**: if the forwarding handler of `o` realizes the law `μ` against the host's
oracle (`FwdRuns`), then `time + N` steps from the start of the handler phase are the handler's
run, followed by `N` steps from the exit configuration with the handler's final words and
channels. -/
theorem lawO_handler (b s : List Bool) (μ : τ → PMF ((Fin (m + 3) → List Bool) × τ))
    (hspec : FwdRuns O' (Hf o) (layout b [] s) μ)
    (hF : ∀ j, F (hTape o j) = tapeOfList (layout b [] s j)) (hP : ∀ j, P (hTape o j) = 0)
    (chs : Fin ops' → Channel Bool) (hchs : ∀ e, (chs e).queryBuffer = []) (t : τ) (N : ℕ)
    (hgood : ∀ f ∈ (ProbOracleComp.runWith O' ((Hf o).machine.runOracleConfigFrom (Hf o).time
        ((Hf o).startCfg (layout b [] s) chs)) t).support,
      ∀ g ∈ (lawO (fwdM Hf A T ws) O' N (exitHf Hf T ws q fl o ip F P out f.1) f.2).support,
        g.1.tapes.state = none) :
    lawO (fwdM Hf A T ws) O' ((Hf o).time + N)
        ⟨(mkR (some (hSt Hf T ws q fl o (some (Hf o).machine.initial))) ip F P out).tapes, chs⟩ t =
      (ProbOracleComp.runWith O' ((Hf o).machine.runOracleConfigFrom (Hf o).time
        ((Hf o).startCfg (layout b [] s) chs)) t).bind
        (fun f => lawO (fwdM Hf A T ws) O' N (exitHf Hf T ws q fl o ip F P out f.1) f.2) := by
  have hstart : (⟨(mkR (some (hSt Hf T ws q fl o (some (Hf o).machine.initial))) ip F P out).tapes,
      chs⟩ : Config (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin ops') x) =
      simOrExitO (embHf Hf T ws q fl o ip F P out) (exitHf Hf T ws q fl o ip F P out)
        ((Hf o).startCfg (layout b [] s) chs) := by
    have e1 : withH o F (wordsCfg [] (some (Hf o).machine.initial) (layout b [] s) []).workTapes
        = F := by
      funext t
      simp only [withH]
      cases hp : hPre o t with
      | none => rfl
      | some j => rw [← hTape_of_hPre hp, hF]; simp [wordsCfg]
    have e2 : withHP o P (wordsCfg [] (some (Hf o).machine.initial) (layout b [] s) []).workTapePos
        = P := by
      funext t
      simp only [withHP, wordsCfg_workTapePos]
      cases hp : hPre o t with
      | none => rfl
      | some j => rw [← hTape_of_hPre hp, hP]
    simp only [simOrExitO, FwdRoutine.startCfg, wordsCfg_state, reduceCtorEq, ite_false, embHf,
      Option.map_some, e1, e2]
  rw [hstart]
  unfold lawO
  exact law_simExitO (Hf o).machine (fwdM Hf A T ws) O' (embHf Hf T ws q fl o ip F P out)
    (exitHf Hf T ws q fl o ip F P out)
    (fun c hc s => lawO_embHf_one Hf A T ws O' q fl o ip F P out c hc s) N (Hf o).time _ t
    (fun f hf => ((hspec chs hchs t).1 f hf).1) hgood

end Handler

/-! ### A query of the simulated machine -/

section Query

variable {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool) {x : List Bool}
  (O' : Fin ops' × List Bool → StateT τ PMF (List Bool)) {σ : Type}

/-- A configuration of the simulated machine as one of the core's simulated machine. -/
abbrev ιA (c : Config kA Bool SA (Fin ops) x) :
    Config kA Bool (Fin (2 * ws.length + 1) ⊕ SA) (Fin ops) x :=
  c.mapState Sum.inr

/-- **The simulation relation**: the inlined machine simulating the configuration `c` of the
simulated machine, with flags `fl`, the encoded handler state `s`, `n` steps left on the clock, and
the host's channels `chs`. -/
def simF (c : Config kA Bool SA (Fin ops) x) (fl : Fin ops → AFlag) (s : List Bool) (n : ℕ)
    (chs : Fin ops' → Channel Bool) :
    Config (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin ops') x :=
  upR Hf A T ws chs (embA (H₀ Hf) T [] (ιA ws c) fl s n)

@[simp] theorem ιA_channels (c : Config kA Bool SA (Fin ops) x) :
    (ιA ws c).channels = c.channels := rfl

@[simp] theorem H₀_initial (o : Fin ops) :
    ((H₀ Hf) o).machine.initial = some (Hf o).machine.initial := rfl

/-- The output and the host oracle's state. -/
def projF {S : Type} (g : Config (nTapes kA ops m) Bool S (Fin ops') x × τ) : List Bool × τ :=
  (g.1.tapes.output, g.2)

/-- The empty channels. -/
def noChs : Fin ops' → Channel Bool := fun _ => {}

/-- **A query** of the simulated machine on `o`, its next state `nx`: within an explicit number
of steps, the inlined machine runs the handler against the host's oracle and resumes the
simulation; in law (output and host state), this is a draw from the joint oracle followed by the
continuation `G`, whatever the host's channels. -/
theorem lawO_query (enc : σ → List Bool) (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool))
    (s : σ) (c : Config kA Bool SA (Fin ops) x) (fl : Fin ops → AFlag) (n : ℕ) (o : Fin ops)
    (nx : SA) (hfl : FlagOK c fl)
    (hspec : FwdRuns O' (Hf o) (layout (c.channels o).queryBuffer [] (enc s))
      (fun t => (Oj (o, (c.channels o).queryBuffer) (s, t)).map
        fun r => (layout (c.channels o).queryBuffer r.1 (enc r.2.1), r.2.2))) :
    ∃ j ≤ (if (c.channels o).answer = [] then 0 else (c.channels o).answerPos.natAbs) +
        2 * (c.channels o).answer.length + 3 * (c.channels o).queryBuffer.length + 7 +
        (Hf o).time,
      ∀ N (t : τ) (G : List Bool × (σ × τ) → PMF (List Bool × τ)),
        (∀ r ∈ (Oj (o, (c.channels o).queryBuffer) (s, t)).support,
          ∀ chs' : Fin ops' → Channel Bool, (∀ e, (chs' e).queryBuffer = []) →
            (∀ g ∈ (lawO (fwdM Hf A T ws) O' N (simF Hf A T ws (c.receive o nx r.1)
                (Function.update fl o (if r.1 = [] then .empty else .right)) (enc r.2.1) n chs')
                r.2.2).support, g.1.tapes.state = none) ∧
            (lawO (fwdM Hf A T ws) O' N (simF Hf A T ws (c.receive o nx r.1)
                (Function.update fl o (if r.1 = [] then .empty else .right)) (enc r.2.1) n chs')
                r.2.2).map projF = G r) →
        ∀ chs : Fin ops' → Channel Bool, (∀ e, (chs e).queryBuffer = []) →
          (∀ g ∈ (lawO (fwdM Hf A T ws) O' (j + N) (upR Hf A T ws chs
              (mkR (some (qS (H₀ Hf) T [] (.inr nx) fl o .cleanStart)) c.tapes.inputPos
                (frameF T (ιA ws c) (enc s)) (frameP (ιA ws c) n) c.tapes.output)) t).support,
              g.1.tapes.state = none) ∧
          (lawO (fwdM Hf A T ws) O' (j + N) (upR Hf A T ws chs
              (mkR (some (qS (H₀ Hf) T [] (.inr nx) fl o .cleanStart)) c.tapes.inputPos
                (frameF T (ιA ws c) (enc s)) (frameP (ιA ws c) n) c.tapes.output)) t).map projF =
            (Oj (o, (c.channels o).queryBuffer) (s, t)).bind G := by
  obtain ⟨jc, hjc, hclean⟩ := lawR_clean (H₀ Hf) (Mw A ws) T [] (.inr nx) fl o c.tapes.inputPos
    (frameF T (ιA ws c) (enc s)) (frameP (ιA ws c) n) c.tapes.output (c.channels o).answer
    (c.channels o).answerPos rfl rfl (hfl o).1 (hfl o).2
  set b := (c.channels o).queryBuffer with hb
  refine ⟨jc + (b.length + 2 + ((Hf o).time + (2 * b.length + 2))), by omega,
    fun N t G hcont chs hchs => ?_⟩
  -- the tapes after the cleaning of the answer
  set F1 := Function.update (frameF (m := m) T (ιA ws c) (enc s)) (Tape.ans o) (fun _ => none)
    with hF1
  set P1 := Function.update (Function.update (frameP (m := m) (ιA ws c) n) (Tape.ans o) 0)
    (Tape.qry o) 0 with hP1
  have hlen : jc + (b.length + 2 + ((Hf o).time + (2 * b.length + 2))) + N =
      jc + (b.length + 2 + ((Hf o).time + (2 * b.length + 2 + N))) := by omega
  -- the cleaning and the rewinding
  have hpre : ∀ chs' : Fin ops' → Channel Bool, ∀ t' : τ,
      lawO (fwdM Hf A T ws) O' (jc + (b.length + 2 + ((Hf o).time + (2 * b.length + 2 + N))))
        (upR Hf A T ws chs' (mkR (some (qS (H₀ Hf) T [] (.inr nx) fl o .cleanStart))
          c.tapes.inputPos (frameF T (ιA ws c) (enc s)) (frameP (ιA ws c) n) c.tapes.output)) t' =
      lawO (fwdM Hf A T ws) O' ((Hf o).time + (2 * b.length + 2 + N))
        ⟨(mkR (some (hSt Hf T ws (.inr nx) fl o (some (Hf o).machine.initial))) c.tapes.inputPos
          F1 P1 c.tapes.output).tapes, chs'⟩ t' := by
    intro chs' t'
    rw [bridge Hf A T ws O' jc _ _ (fun r h => ⟨_, (Option.some_injective _ h).symm⟩)
      (fun r h => ⟨_, (Option.some_injective _ h).symm⟩) hclean ⟨_, rfl, by simp [IsZ]⟩]
    rw [bridge Hf A T ws O' (b.length + 2) _ _ (fun r h => ⟨_, (Option.some_injective _ h).symm⟩)
      (fun r h => ⟨_, (Option.some_injective _ h).symm⟩)
      (fun N' => lawR_rewind (H₀ Hf) (Mw A ws) T [] (.inr nx) fl o _ _ _ _ b
        (by simp [hF1, frameF, hb]) (by simp [frameP, hb]) N') ⟨_, rfl, by simp [IsZ]⟩]
    rfl
  -- the exit: erase the query and resume the simulation
  have hexit : ∀ r : List Bool × (σ × τ), ∀ chs' : Fin ops' → Channel Bool, ∀ t' : τ,
      lawO (fwdM Hf A T ws) O' (2 * b.length + 2 + N)
        (upR Hf A T ws chs' (mkR (some (qS (H₀ Hf) T [] (.inr nx) fl o .qToEnd)) c.tapes.inputPos
          (withH o F1 (fun j => tapeOfList (layout b r.1 (enc r.2.1) j)))
          (withHP o P1 (fun _ => 0)) c.tapes.output)) t' =
      lawO (fwdM Hf A T ws) O' N (simF Hf A T ws (c.receive o nx r.1)
        (Function.update fl o (if r.1 = [] then .empty else .right)) (enc r.2.1) n chs') t' := by
    intro r chs' t'
    rw [bridge Hf A T ws O' (2 * b.length + 2) _ _
      (fun r h => ⟨_, (Option.some_injective _ h).symm⟩)
      (fun r h => ⟨_, (Option.some_injective _ h).symm⟩)
      (fun N' => lawR_eraseQuery (H₀ Hf) (Mw A ws) T [] (.inr nx) fl o _ _ _ _ b
        (by simp [withH, hPre]) (by simp [withHP, hPre]) N') ⟨_, rfl, by simp [IsZ]⟩]
    unfold simF
    exact congrArg (fun ρ => lawO (fwdM Hf A T ws) O' N (upR Hf A T ws chs' ρ) t')
      (after_query (H₀ Hf) T [] (ιA ws c) fl n o (.inr nx) (enc s) r.1 (enc r.2.1))
  have hFh : ∀ j, F1 (hTape o j) = tapeOfList (layout b [] (enc s) j) := by
    intro j
    unfold hTape layout
    split_ifs with h0 h1 h2 <;> simp [hF1, frameF, hb]
  have hPh : ∀ j, P1 (hTape o j) = 0 := by
    intro j
    unfold hTape
    split_ifs with h0 h1 h2 <;> simp [hP1, frameP]
  -- the runs of the handler
  have hrun : ∀ f ∈ (ProbOracleComp.runWith O' ((Hf o).machine.runOracleConfigFrom (Hf o).time
      ((Hf o).startCfg (layout b [] (enc s)) chs)) t).support,
      ∃ r : List Bool × (σ × τ), r ∈ (Oj (o, b) (s, t)).support ∧ f.2 = r.2.2 ∧
        (∀ e, (f.1.channels e).queryBuffer = []) ∧
        f.1.tapes.workTapes = (fun j => tapeOfList (layout b r.1 (enc r.2.1) j)) ∧
        exitHf Hf T ws (.inr nx) fl o c.tapes.inputPos F1 P1 c.tapes.output f.1 =
          upR Hf A T ws f.1.channels (mkR (some (qS (H₀ Hf) T [] (.inr nx) fl o .qToEnd))
            c.tapes.inputPos (withH o F1 (fun j => tapeOfList (layout b r.1 (enc r.2.1) j)))
            (withHP o P1 (fun _ => 0)) c.tapes.output) := by
    intro f hf
    obtain ⟨-, hpos, hbuf⟩ := (hspec chs hchs t).1 f hf
    have hmem : (f.1.tapes.workTapes, f.2) ∈ (((Oj (o, b) (s, t)).map
        (fun r => (layout b r.1 (enc r.2.1), r.2.2))).map
          (fun r : (Fin (m + 3) → List Bool) × τ => (fun i => tapeOfList (r.1 i), r.2))).support := by
      rw [← (hspec chs hchs t).2]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨f, hf, rfl⟩
    rw [PMF.map_comp] at hmem
    obtain ⟨r, hr, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    simp only [Function.comp_apply, Prod.mk.injEq] at he
    refine ⟨r, hr, he.2.symm, hbuf, he.1.symm, ?_⟩
    unfold exitHf
    rw [show f.1.tapes.workTapePos = fun _ => 0 from funext hpos, ← he.1]
    rfl
  have hcont' : ∀ f ∈ (ProbOracleComp.runWith O' ((Hf o).machine.runOracleConfigFrom (Hf o).time
      ((Hf o).startCfg (layout b [] (enc s)) chs)) t).support,
      ∃ r : List Bool × (σ × τ), r ∈ (Oj (o, b) (s, t)).support ∧
        lawO (fwdM Hf A T ws) O' (2 * b.length + 2 + N)
          (exitHf Hf T ws (.inr nx) fl o c.tapes.inputPos F1 P1 c.tapes.output f.1) f.2 =
        lawO (fwdM Hf A T ws) O' N (simF Hf A T ws (c.receive o nx r.1)
          (Function.update fl o (if r.1 = [] then .empty else .right)) (enc r.2.1) n f.1.channels)
          r.2.2 ∧ (∀ e, (f.1.channels e).queryBuffer = []) := by
    intro f hf
    obtain ⟨r, hr, h2, hbuf, -, he⟩ := hrun f hf
    exact ⟨r, hr, by rw [he, hexit, h2], hbuf⟩
  have hhandler := lawO_handler Hf A T ws O' (.inr nx) fl o c.tapes.inputPos F1 P1 c.tapes.output b
    (enc s) _ hspec hFh hPh chs hchs t (2 * b.length + 2 + N) (by
      intro f hf g hg
      obtain ⟨r, hr, he, hbuf⟩ := hcont' f hf
      rw [he] at hg
      exact ((hcont r hr f.1.channels hbuf).1 g hg))
  rw [hlen, hpre, hhandler]
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨f, hf, hg⟩ := (PMF.mem_support_bind_iff _ _ _).mp hg
    obtain ⟨r, hr, he, hbuf⟩ := hcont' f hf
    rw [he] at hg
    exact (hcont r hr f.1.channels hbuf).1 g hg
  · -- the continuation depends only on the final words and the host state
    set Φ : (Fin (m + 3) → ℤ → Option Bool) × τ → PMF (List Bool × τ) := fun p =>
      (lawO (fwdM Hf A T ws) O' (2 * b.length + 2 + N)
        (upR Hf A T ws noChs (mkR (some (qS (H₀ Hf) T [] (.inr nx) fl o .qToEnd))
          c.tapes.inputPos (withH o F1 p.1) (withHP o P1 (fun _ => 0)) c.tapes.output)) p.2).map
        projF with hΦ
    have hΦr : ∀ r ∈ (Oj (o, b) (s, t)).support,
        Φ (fun j => tapeOfList (layout b r.1 (enc r.2.1) j), r.2.2) = G r := by
      intro r hr
      simp only [hΦ]
      rw [hexit r noChs r.2.2]
      exact (hcont r hr noChs (fun _ => rfl)).2
    rw [PMF.map_bind]
    calc ((ProbOracleComp.runWith O' ((Hf o).machine.runOracleConfigFrom (Hf o).time
          ((Hf o).startCfg (layout b [] (enc s)) chs)) t).bind fun f =>
          (lawO (fwdM Hf A T ws) O' (2 * b.length + 2 + N)
            (exitHf Hf T ws (.inr nx) fl o c.tapes.inputPos F1 P1 c.tapes.output f.1) f.2).map
            projF)
        = (ProbOracleComp.runWith O' ((Hf o).machine.runOracleConfigFrom (Hf o).time
          ((Hf o).startCfg (layout b [] (enc s)) chs)) t).bind fun f =>
            Φ (f.1.tapes.workTapes, f.2) := by
          apply Probability.PMF.bind_congr_on_support
          intro f hf
          obtain ⟨r, hr, h2, hbuf, hW, he⟩ := hrun f hf
          rw [he, hexit r f.1.channels f.2, h2, (hcont r hr f.1.channels hbuf).2, hW, hΦr r hr]
      _ = (Oj (o, b) (s, t)).bind G := by
          rw [show (fun f : Config (m + 3) Bool (Hf o).State (Fin ops') [] × τ =>
              Φ (f.1.tapes.workTapes, f.2)) = Φ ∘ (fun f => (f.1.tapes.workTapes, f.2)) from rfl,
            ← PMF.bind_map, (hspec chs hchs t).2, PMF.map_comp, PMF.bind_map]
          apply Probability.PMF.bind_congr_on_support
          intro r hr
          exact hΦr r hr

end Query

/-! ### Correctness of the simulation -/

section SimLaw

variable {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool) {x : List Bool}
  (O' : Fin ops' × List Bool → StateT τ PMF (List Bool)) {σ : Type}

/-- The output and the host part of the joint state, for the simulated machine. -/
def projJ (r : Config kA Bool SA (Fin ops) x × (σ × τ)) : List Bool × τ :=
  (r.1.tapes.output, r.2.2)

theorem lawO_halted {k : ℕ} {S O : Type} [DecidableEq O] (M : MultiTapePTM k Bool S O)
    (O'' : O × List Bool → StateT τ PMF (List Bool)) (N : ℕ) (cfg : Config k Bool S O x) (t : τ)
    (h : cfg.tapes.state = none) : lawO M O'' N cfg t = PMF.pure (cfg, t) :=
  law_halted _ _ _ _ _ h

theorem simF_halted (c : Config kA Bool SA (Fin ops) x) (hc : c.tapes.state = none)
    (fl : Fin ops → AFlag) (s : List Bool) (n N : ℕ) (chs : Fin ops' → Channel Bool) (t : τ) :
    lawO (fwdM Hf A T ws) O' N (simF Hf A T ws c fl s n chs) t =
      PMF.pure (simF Hf A T ws c fl s n chs, t) :=
  law_halted _ _ _ _ _ (by simp [simF, upR, liftC, Config.mapState, embA, mkR, hc])

/-- **Correctness of the simulation**: from the simulation of a configuration `c` of the simulated
machine with `n` steps left on the clock, whatever the host's channels (with empty query buffers),
the inlined machine halts within `n * K + pot c + 1` steps, and the joint law of its output and of
the host oracle's state is that of the output of the simulated machine run for `n` steps against
the joint oracle `Oj` and of the host part of the joint state. -/
theorem lawO_sim (enc : σ → List Bool) (InvS : σ → Prop) (L Q : ℕ)
    (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool))
    (hQ : ∀ o, (Hf o).time ≤ Q)
    (hH : ∀ o b s, b.length ≤ T → InvS s → FwdRuns O' (Hf o) (layout b [] (enc s))
      (fun t => (Oj (o, b) (s, t)).map fun r => (layout b r.1 (enc r.2.1), r.2.2)))
    (hInv : ∀ o b s t, b.length ≤ T → InvS s → ∀ r ∈ (Oj (o, b) (s, t)).support,
      InvS r.2.1 ∧ r.1.length ≤ L) :
    ∀ n (c : Config kA Bool SA (Fin ops) x) (s : σ) (t : τ) fl,
      Good T L (fun p : σ × τ => InvS p.1) n c (s, t) fl →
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
            · refine ⟨by omega, fun o => ?_, fun o => ?_, ?_, hg.inv⟩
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
            (hH op b s (by omega) hg.inv)
          have hpot := pot_receive c op nx
          have hNj : j ≤ N' := by
            have := hQ op
            have := hg.ans_le op
            split_ifs at hj with ha <;> simp only [ha, ite_true, ite_false] at hpot <;>
              nlinarith [hpot []]
          obtain ⟨N'', rfl⟩ : ∃ N'', N' = j + N'' := ⟨N' - j, by omega⟩
          have hgood' : ∀ r ∈ (Oj (op, b) (s, t)).support,
              Good T L (fun p : σ × τ => InvS p.1) n (c.receive op nx r.1) r.2
                (Function.update fl op (if r.1 = [] then .empty else .right)) ∧
              n * (Q + 2 * L + 4 * ops + 9) + pot (c.receive op nx r.1) + 1 ≤ N'' := by
            intro r hr
            obtain ⟨hinv, hlen⟩ := hInv op b s t (by omega) hg.inv r hr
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

/-! ### Writing the initial handler state -/

section WsPhase

variable {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool) {x : List Bool}
  (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))

/-- One deterministic step of the inlined machine from a named configuration. -/
theorem lawO_mkR_step (N : ℕ) (q : FState kA SA Hf T ws) (ip : Fin (x.length + 2))
    (F : Tape kA ops m → ℤ → Option Bool) (P : Tape kA ops m → ℤ) (out : List Bool)
    (chs : Fin ops' → Channel Bool) (t : τ) (d : SignType)
    (W : Tape kA ops m → Option (Option Bool) × SignType) (o : Option Bool)
    (q' : Option (FState kA SA Hf T ws))
    (htr : ∀ inp ans bit, (fwdM Hf A T ws).tr q inp (fun i => F (kind i) (P (kind i))) ans bit =
      .step (mkAct d W o q') (fun _ => none) (fun _ => 0)) :
    lawO (fwdM Hf A T ws) O' (N + 1) ⟨(mkR (some q) ip F P out).tapes, chs⟩ t =
      lawO (fwdM Hf A T ws) O' N ⟨(mkR q' (moveInputPos ip d) (fun t => wr (F t) (P t) (W t).1)
        (fun t => P t + (W t).2) (out ++ o.toList)).tapes, chs⟩ t := by
  have hc : (⟨(mkR (some q) ip F P out).tapes, chs⟩ :
      Config (nTapes kA ops m) Bool (FState kA SA Hf T ws) (Fin ops') x).step (mkAct d W o q')
        (fun _ => none) (fun _ => 0) =
      ⟨(mkR q' (moveInputPos ip d) (fun t => wr (F t) (P t) (W t).1)
        (fun t => P t + (W t).2) (out ++ o.toList)).tapes, chs⟩ := by
    refine Config.ext ?_ (funext fun e => ?_)
    · have := congrArg Config.tapes (step_mkR (x := x) (S := FState kA SA Hf T ws) (some q) ip F P
        out d W o q')
      exact this
    · simp only [Config.step]
      ext <;> simp
  unfold lawO
  rw [law_succ_det _ _ N _ t rfl (action := mkAct d W o q') (symbol := fun _ => none)
    (move := fun _ => 0) (fun bit => htr _ _ bit), hc]

/-- A step of the writing of `ws`. -/
theorem lawO_ws_write (fl : Fin ops → AFlag) (i : ℕ) (hi : i < ws.length) (ip : Fin (x.length + 2))
    (F : Tape kA ops m → ℤ → Option Bool) (P : Tape kA ops m → ℤ) (out : List Bool)
    (chs : Fin ops' → Channel Bool) (t : τ) (N : ℕ) :
    lawO (fwdM Hf A T ws) O' (N + 1) ⟨(mkR (some (sSt Hf T ws (.inl ⟨i, by omega⟩) fl)) ip
        (Function.update F .st (tapeOfList (ws.take i))) (Function.update P .st i) out).tapes, chs⟩
        t =
      lawO (fwdM Hf A T ws) O' N ⟨(mkR (some (sSt Hf T ws (.inl ⟨i + 1, by omega⟩) fl)) ip
        (Function.update F .st (tapeOfList (ws.take (i + 1))))
        (Function.update P .st ((i + 1 : ℕ) : ℤ)) out).tapes, chs⟩ t := by
  rw [lawO_mkR_step Hf A T ws O' N _ ip _ _ out chs t 0 (mv1 .st (some (some ws[i])) 1) none
    (some (sSt Hf T ws (.inl ⟨i + 1, by omega⟩) fl)) (fun inp ans bit => by
      show MultiTapeMachine.Action.step (wsAct Hf A T ws fl ⟨i, by omega⟩) _ _ = _
      simp only [wsAct, hi, dite_true])]
  simp only [wr_mv1, pos_mv1, moveInputPos_zero, Option.toList_none, List.append_nil,
    Function.update_idem, Function.update_self]
  congr 4
  · simp only [wr]
    rw [take_succ_eq ws i hi, tapeOfList_append_single, List.length_take, min_eq_left (by omega)]

/-- A step of the rewinding of `st`. -/
theorem lawO_ws_back (fl : Fin ops → AFlag) (i : ℕ) (hi1 : ws.length ≤ i) (hi : i < 2 * ws.length)
    (ip : Fin (x.length + 2))
    (F : Tape kA ops m → ℤ → Option Bool) (P : Tape kA ops m → ℤ) (out : List Bool)
    (chs : Fin ops' → Channel Bool) (t : τ) (N : ℕ) :
    lawO (fwdM Hf A T ws) O' (N + 1) ⟨(mkR (some (sSt Hf T ws (.inl ⟨i, by omega⟩) fl)) ip
        (Function.update F .st (tapeOfList ws)) (Function.update P .st ((2 * ws.length - i : ℕ) : ℤ))
        out).tapes, chs⟩ t =
      lawO (fwdM Hf A T ws) O' N ⟨(mkR (some (sSt Hf T ws (.inl ⟨i + 1, by omega⟩) fl)) ip
        (Function.update F .st (tapeOfList ws))
        (Function.update P .st ((2 * ws.length - (i + 1) : ℕ) : ℤ)) out).tapes, chs⟩ t := by
  rw [lawO_mkR_step Hf A T ws O' N _ ip _ _ out chs t 0 (mv1 .st none (-1)) none
    (some (sSt Hf T ws (.inl ⟨i + 1, by omega⟩) fl)) (fun inp ans bit => by
      show MultiTapeMachine.Action.step (wsAct Hf A T ws fl ⟨i, by omega⟩) _ _ = _
      simp only [wsAct, show ¬ i < ws.length by omega, hi, dite_true, dite_false])]
  simp only [wr_mv1, pos_mv1, moveInputPos_zero, Option.toList_none, List.append_nil,
    Function.update_idem, Function.update_self, wr_none]
  congr 4
  push_cast [show i + 1 ≤ 2 * ws.length by omega, show i ≤ 2 * ws.length by omega]
  congr 1
  simp only [SignType.coe_one]
  ring

/-- The last step: the simulation of `A` starts. -/
theorem lawO_ws_last (fl : Fin ops → AFlag) (ip : Fin (x.length + 2))
    (F : Tape kA ops m → ℤ → Option Bool) (P : Tape kA ops m → ℤ) (out : List Bool)
    (chs : Fin ops' → Channel Bool) (t : τ) (N : ℕ) :
    lawO (fwdM Hf A T ws) O' (N + 1) ⟨(mkR (some (sSt Hf T ws (.inl ⟨2 * ws.length, by omega⟩) fl))
        ip F P out).tapes, chs⟩ t =
      lawO (fwdM Hf A T ws) O' N ⟨(mkR (some (sSt Hf T ws (.inr A.initial) fl)) ip F P out).tapes,
        chs⟩ t := by
  rw [lawO_mkR_step Hf A T ws O' N _ ip _ _ out chs t 0 noop none
    (some (sSt Hf T ws (.inr A.initial) fl)) (fun inp ans bit => by
      show MultiTapeMachine.Action.step (wsAct Hf A T ws fl ⟨2 * ws.length, by omega⟩) _ _ = _
      simp only [wsAct, show ¬ 2 * ws.length < ws.length by omega, lt_irrefl, dite_false])]
  simp [noop, wr]

/-- **The writing phase**: `2 |ws| + 1` steps write `ws` on `st`, rewind it, and start the
simulation of `A`. -/
theorem lawO_ws (fl : Fin ops → AFlag) (ip : Fin (x.length + 2))
    (F : Tape kA ops m → ℤ → Option Bool) (P : Tape kA ops m → ℤ) (out : List Bool)
    (hF : F .st = tapeOfList []) (hP : P .st = 0)
    (chs : Fin ops' → Channel Bool) (t : τ) (N : ℕ) :
    lawO (fwdM Hf A T ws) O' (2 * ws.length + 1 + N)
        ⟨(mkR (some (sSt Hf T ws (.inl ⟨0, by omega⟩) fl)) ip F P out).tapes, chs⟩ t =
      lawO (fwdM Hf A T ws) O' N ⟨(mkR (some (sSt Hf T ws (.inr A.initial) fl)) ip
        (Function.update F .st (tapeOfList ws)) P out).tapes, chs⟩ t := by
  have hwrite : ∀ k, k ≤ ws.length → ∀ N', lawO (fwdM Hf A T ws) O' (k + N')
      ⟨(mkR (some (sSt Hf T ws (.inl ⟨ws.length - k, by omega⟩) fl)) ip
        (Function.update F .st (tapeOfList (ws.take (ws.length - k))))
        (Function.update P .st ((ws.length - k : ℕ) : ℤ)) out).tapes, chs⟩ t =
      lawO (fwdM Hf A T ws) O' N' ⟨(mkR (some (sSt Hf T ws (.inl ⟨ws.length, by omega⟩) fl)) ip
        (Function.update F .st (tapeOfList ws))
        (Function.update P .st ((ws.length : ℕ) : ℤ)) out).tapes, chs⟩ t := by
    intro k
    induction k with
    | zero => intro _ N'; simp
    | succ k ih =>
      intro hk N'
      rw [show k + 1 + N' = (k + N') + 1 by omega,
        lawO_ws_write Hf A T ws O' fl (ws.length - (k + 1)) (by omega) ip F P out chs t]
      have e : ∀ h1 h2, (⟨ws.length - (k + 1) + 1, h1⟩ : Fin (2 * ws.length + 1)) =
          ⟨ws.length - k, h2⟩ := fun _ _ => Fin.ext (by simp; omega)
      rw [e _ (by omega), show ws.length - (k + 1) + 1 = ws.length - k by omega]
      exact ih (by omega) N'
  have hback : ∀ k, k ≤ ws.length → ∀ N', lawO (fwdM Hf A T ws) O' (k + N')
      ⟨(mkR (some (sSt Hf T ws (.inl ⟨2 * ws.length - k, by omega⟩) fl)) ip
        (Function.update F .st (tapeOfList ws))
        (Function.update P .st ((2 * ws.length - (2 * ws.length - k) : ℕ) : ℤ)) out).tapes, chs⟩
        t =
      lawO (fwdM Hf A T ws) O' N' ⟨(mkR (some (sSt Hf T ws (.inl ⟨2 * ws.length, by omega⟩) fl))
        ip (Function.update F .st (tapeOfList ws))
        (Function.update P .st ((2 * ws.length - 2 * ws.length : ℕ) : ℤ)) out).tapes, chs⟩ t := by
    intro k
    induction k with
    | zero => intro _ N'; simp
    | succ k ih =>
      intro hk N'
      rw [show k + 1 + N' = (k + N') + 1 by omega,
        lawO_ws_back Hf A T ws O' fl (2 * ws.length - (k + 1)) (by omega) (by omega) ip F P out
          chs t]
      have e : ∀ h1 h2, (⟨2 * ws.length - (k + 1) + 1, h1⟩ : Fin (2 * ws.length + 1)) =
          ⟨2 * ws.length - k, h2⟩ := fun _ _ => Fin.ext (by simp; omega)
      rw [e _ (by omega), show 2 * ws.length - (k + 1) + 1 = 2 * ws.length - k by omega]
      exact ih (by omega) N'
  have e0 : Function.update F .st (tapeOfList []) = F := by rw [← hF, Function.update_eq_self]
  have e1 : Function.update P .st 0 = P := by rw [← hP, Function.update_eq_self]
  rw [show 2 * ws.length + 1 + N = ws.length + (ws.length + (1 + N)) by omega]
  have h0 := hwrite ws.length le_rfl (ws.length + (1 + N))
  have e : ∀ h1 h2, (⟨ws.length - ws.length, h1⟩ : Fin (2 * ws.length + 1)) = ⟨0, h2⟩ :=
    fun _ _ => Fin.ext (by simp)
  rw [e _ (by omega)] at h0
  simp only [Nat.sub_self, List.take_zero, Nat.cast_zero] at h0
  rw [e0, e1] at h0
  rw [h0]
  have h1 := hback ws.length le_rfl (1 + N)
  have e' : ∀ h1 h2, (⟨2 * ws.length - ws.length, h1⟩ : Fin (2 * ws.length + 1)) =
      ⟨ws.length, h2⟩ := fun _ _ => Fin.ext (by simp; omega)
  rw [e' _ (by omega), show 2 * ws.length - (2 * ws.length - ws.length) = ws.length by omega,
    Nat.sub_self, Nat.cast_zero, e1] at h1
  rw [h1, Nat.add_comm 1 N, lawO_ws_last]

end WsPhase

/-! ### The law of the inlined machine -/

section Main

variable {kA ops ops' m : ℕ} {SA : Type} (Hf : Fin ops → FwdRoutine (m + 3) ops')
  (A : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (ws : List Bool) {x : List Bool}
  (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))

/-- The clock of the inlined machine: the preparation of the clock (at most `4 T + 4 h + 4`
steps), the writing of the initial handler state (`2 |ws| + 1` steps), the simulation. -/
def fwdTime (T h Q L ops l : ℕ) : ℕ :=
  (4 * T + 4 * h + 4) + (2 * l + 1) + (T * (Q + 2 * L + 4 * ops + 9) + 1)

/-- **The run law of the inlined machine** from its initial configuration. -/
theorem lawO_fwdM {σ : Type} (enc : σ → List Bool) (InvS : σ → Prop) (L Q : ℕ)
    (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool))
    (hQ : ∀ o, (Hf o).time ≤ Q)
    (hH : ∀ o b s, b.length ≤ T → InvS s → FwdRuns O' (Hf o) (layout b [] (enc s))
      (fun t => (Oj (o, b) (s, t)).map fun r => (layout b r.1 (enc r.2.1), r.2.2)))
    (hInv : ∀ o b s t, b.length ≤ T → InvS s → ∀ r ∈ (Oj (o, b) (s, t)).support,
      InvS r.2.1 ∧ r.1.length ≤ L)
    (s₀ : σ) (hs₀ : InvS s₀) (henc : enc s₀ = ws) (t : τ) :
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
  have hgood : Good T L (fun p : σ × τ => InvS p.1) T (A.initialConfig x) (s₀, t)
      (fun _ => .empty) :=
    ⟨le_rfl, fun o => by simp [MultiTapeMachine.initialConfig],
      fun o => by simp [MultiTapeMachine.initialConfig],
      fun o => by simp [MultiTapeMachine.initialConfig], hs₀⟩
  have hpot : pot (A.initialConfig x) = 0 := by
    simp [pot, MultiTapeMachine.initialConfig]
  have := (lawO_sim Hf A T ws O' enc InvS L Q Oj hQ hH hInv T (A.initialConfig x) s₀ t _ hgood
    ((4 * T + 4 * (clockDigits kA T).length + 4 - tp) + (T * (Q + 2 * L + 4 * ops + 9) + 1))
    (by rw [hpot]; omega) noChs (fun _ => rfl)).2
  rw [henc] at this
  exact this

end Main

/-! ### The inlined machine as a `Machine`, and its cost -/

section Pack

variable {ops ops' m : ℕ} (Hf : Fin ops → FwdRoutine (m + 3) ops')

/-- The simulated machine with the writing states, as a `Machine` (only its size is used). -/
noncomputable def wsMachine (A : Machine ops) (ws : List Bool) : Machine ops :=
  Machine.ofPTMOps (Mw A.machine ws) A.time

/-- **The inlined machine with forwarding handlers**: it runs `A` on its own input, the queries
of `A` answered by the routines `Hf` (which may query the host's channels), the handler state
starting as `ws`. -/
noncomputable def fwdMachine (A : Machine ops) (ws : List Bool) (Q L : ℕ) : Machine ops' :=
  Machine.ofPTMOps (fwdM Hf A.machine A.time ws)
    (fwdTime A.time (clockDigits A.tapes A.time).length Q L ops ws.length)

/-- **The law of the inlined machine**: against the host's oracle `O'` from `t`, its output and
the final host state are those of `A` against the joint oracle `Oj` from `(s₀, t)`, when the
routines realize `Oj` (`FwdRuns`) on the encoded states satisfying `InvS`. -/
theorem runWith_fwdMachine (A : Machine ops) (ws : List Bool) (Q L : ℕ) {σ : Type}
    (O' : Fin ops' × List Bool → StateT τ PMF (List Bool)) (enc : σ → List Bool)
    (InvS : σ → Prop) (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool))
    (hQ : ∀ o, (Hf o).time ≤ Q)
    (hH : ∀ o b s, b.length ≤ A.time → InvS s → FwdRuns O' (Hf o) (layout b [] (enc s))
      (fun t => (Oj (o, b) (s, t)).map fun r => (layout b r.1 (enc r.2.1), r.2.2)))
    (hInv : ∀ o b s t, b.length ≤ A.time → InvS s → ∀ r ∈ (Oj (o, b) (s, t)).support,
      InvS r.2.1 ∧ r.1.length ≤ L)
    (s₀ : σ) (hs₀ : InvS s₀) (henc : enc s₀ = ws) (x : List Bool) (t : τ) :
    (fwdMachine Hf A ws Q L).runWith O' x t =
      (A.runWith Oj x (s₀, t)).map fun r => (r.1, r.2.2) := by
  have h := lawO_fwdM Hf A.machine A.time ws O' enc InvS L Q Oj hQ hH hInv s₀ hs₀ henc t (x := x)
  rw [fwdMachine, Machine.runWith_ofPTMOps, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map]
  unfold lawO at h
  refine h.trans ?_
  unfold Machine.runWith lawA
  rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

theorem card_FState (A : Machine ops) (ws : List Bool) :
    Fintype.card (FState A.tapes (Fin A.states) Hf A.time ws) =
      inlineStatesLin (wsMachine A ws) (H₀ Hf) := by
  rw [← Machine.states_inlineOracleLin (wsMachine A ws) (H₀ Hf) 0 0]
  simp only [Machine.inlineOracleLin, Machine.states_ofPTMOps]
  exact Fintype.card_congr (Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)) (Equiv.refl _)))

/-- The factor of the description length for the host's channels. -/
def chanFactor (ops' : ℕ) : ℕ := 3 ^ ops' * (1 + 4 * ops' + Nat.size ops')

theorem descLen_fwdMachine_le (A : Machine ops) (ws : List Bool) (Q L : ℕ) :
    (fwdMachine Hf A ws Q L).descLen ≤
      chanFactor ops' * ((wsMachine A ws).inlineOracleLin (H₀ Hf) Q L).descLen := by
  have hS : (fwdMachine Hf A ws Q L).states =
      ((wsMachine A ws).inlineOracleLin (H₀ Hf) Q L).states := by
    rw [Machine.states_inlineOracleLin, fwdMachine, Machine.states_ofPTMOps, card_FState]
  have hk : (fwdMachine Hf A ws Q L).tapes =
      ((wsMachine A ws).inlineOracleLin (H₀ Hf) Q L).tapes := rfl
  unfold Machine.descLen
  rw [hS, hk]
  set S := ((wsMachine A ws).inlineOracleLin (H₀ Hf) Q L).states
  set k := ((wsMachine A ws).inlineOracleLin (H₀ Hf) Q L).tapes
  have he : Machine.entryBits k S ops' ≤ (1 + 4 * ops' + Nat.size ops') *
      Machine.entryBits k S 0 := by
    simp only [Machine.entryBits, Nat.size_zero]
    nlinarith
  unfold chanFactor
  calc 6 * S * 3 ^ k * 3 ^ ops' * Machine.entryBits k S ops'
      ≤ 6 * S * 3 ^ k * 3 ^ ops' * ((1 + 4 * ops' + Nat.size ops') * Machine.entryBits k S 0) :=
        Nat.mul_le_mul_left _ he
    _ = 3 ^ ops' * (1 + 4 * ops' + Nat.size ops') * (6 * S * 3 ^ k * 3 ^ 0 *
        Machine.entryBits k S 0) := by ring

theorem one_le_chanFactor (ops' : ℕ) : 1 ≤ chanFactor ops' :=
  Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)

/-- The factor of the cost of the inlined machine over that of `wsMachine A ws`. -/
noncomputable def fwdFactor0 (Hf : Fin ops → FwdRoutine (m + 3) ops') (Q L l : ℕ) : ℕ :=
  chanFactor ops' * linFactor (H₀ Hf) Q L + (2 * l + 1)

theorem cost_fwdMachine_le0 (A : Machine ops) (ws : List Bool) (Q L : ℕ) :
    (fwdMachine Hf A ws Q L).cost ≤ fwdFactor0 Hf Q L ws.length * (wsMachine A ws).cost := by
  have hd := descLen_fwdMachine_le Hf A ws Q L
  have hc := Machine.cost_inlineOracleLin_le (wsMachine A ws) (H₀ Hf) Q L
  have ht : (fwdMachine Hf A ws Q L).time =
      ((wsMachine A ws).inlineOracleLin (H₀ Hf) Q L).time + (2 * ws.length + 1) := by
    have e1 : (wsMachine A ws).time = A.time := rfl
    have e2 : (wsMachine A ws).tapes = A.tapes := rfl
    simp only [fwdMachine, Machine.time_ofPTMOps, Machine.time_inlineOracleLin, fwdTime,
      inlineTimeLin, e1, e2]
    ring
  have h1 := one_le_chanFactor ops'
  have h2 := (wsMachine A ws).one_le_cost
  unfold Machine.cost at hc ⊢
  rw [ht]
  unfold fwdFactor0
  set D := ((wsMachine A ws).inlineOracleLin (H₀ Hf) Q L).descLen
  set Tt := ((wsMachine A ws).inlineOracleLin (H₀ Hf) Q L).time
  set C := (wsMachine A ws).time + (wsMachine A ws).descLen
  have : Tt + D ≤ linFactor (H₀ Hf) Q L * C := hc
  have h3 : Tt ≤ chanFactor ops' * Tt := Nat.le_mul_of_pos_left _ h1
  have h4 : 2 * ws.length + 1 ≤ (2 * ws.length + 1) * C := Nat.le_mul_of_pos_right _ h2
  nlinarith

/-- The factor of the writing states. -/
def wsFactor (l : ℕ) : ℕ := (2 * l + 2) * (Nat.size (2 * l + 1) + 2)

theorem cost_wsMachine_le (A : Machine ops) (ws : List Bool) :
    (wsMachine A ws).cost ≤ wsFactor ws.length * A.cost := by
  have hs : (wsMachine A ws).states = (2 * ws.length + 1) + A.states := by
    simp [wsMachine, Mw]
  have hpos : 0 < A.states := Fin.pos A.machine.initial
  have hd : (wsMachine A ws).descLen = 6 * ((2 * ws.length + 1) + A.states) * 3 ^ A.tapes *
      3 ^ ops * Machine.entryBits A.tapes ((2 * ws.length + 1) + A.states) ops := by
    rw [Machine.descLen, hs]; rfl
  have he : Machine.entryBits A.tapes ((2 * ws.length + 1) + A.states) ops ≤
      (Nat.size (2 * ws.length + 1) + 2) * Machine.entryBits A.tapes A.states ops := by
    have := size_add_le' (2 * ws.length + 1) A.states
    simp only [Machine.entryBits] at this ⊢
    nlinarith
  have hst : (2 * ws.length + 1) + A.states ≤ (2 * ws.length + 2) * A.states := by nlinarith
  have hD : (wsMachine A ws).descLen ≤ wsFactor ws.length * A.descLen := by
    rw [hd, Machine.descLen, wsFactor]
    calc 6 * ((2 * ws.length + 1) + A.states) * 3 ^ A.tapes * 3 ^ ops *
          Machine.entryBits A.tapes ((2 * ws.length + 1) + A.states) ops
        ≤ 6 * ((2 * ws.length + 2) * A.states) * 3 ^ A.tapes * 3 ^ ops *
          ((Nat.size (2 * ws.length + 1) + 2) * Machine.entryBits A.tapes A.states ops) := by
          gcongr
      _ = _ := by ring
  have h1 : 1 ≤ wsFactor ws.length := Nat.mul_pos (by omega) (by omega)
  have htime : (wsMachine A ws).time = A.time := rfl
  unfold Machine.cost
  rw [htime]
  nlinarith

theorem wsFactor_mono {l l' : ℕ} (h : l ≤ l') : wsFactor l ≤ wsFactor l' := by
  unfold wsFactor
  have := Nat.size_le_size (show 2 * l + 1 ≤ 2 * l' + 1 by omega)
  gcongr

theorem fwdFactor0_mono (Q L : ℕ) {l l' : ℕ} (h : l ≤ l') :
    fwdFactor0 Hf Q L l ≤ fwdFactor0 Hf Q L l' := by
  unfold fwdFactor0; omega

/-- **Cost of the inlined machine**: linear in the cost of `A`, with a factor depending only on
the handlers, `Q`, `L` and the length of the initial handler state. -/
theorem cost_fwdMachine_le (A : Machine ops) (ws : List Bool) (Q L : ℕ) :
    (fwdMachine Hf A ws Q L).cost ≤
      (fwdFactor0 Hf Q L ws.length * wsFactor ws.length) * A.cost := by
  have h1 := cost_fwdMachine_le0 Hf A ws Q L
  have h2 := cost_wsMachine_le A ws
  calc (fwdMachine Hf A ws Q L).cost ≤ fwdFactor0 Hf Q L ws.length * (wsMachine A ws).cost := h1
    _ ≤ fwdFactor0 Hf Q L ws.length * (wsFactor ws.length * A.cost) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

end Pack

end Foundations.InlineFwd
