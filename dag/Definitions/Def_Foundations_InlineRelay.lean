import SigabaNeoStd.Machines.Compose.DigitPrep
import SigabaNeoStd.Machines.Inline.InitStructCost

/-!
# Relaying reductions: an oracle adversary inside a machine with its own oracle channels

The core's inlining kit (`SigabaNeoStd.Machines.Inline`, `Machine.inlineOracleInit`) answers the
queries of an oracle machine `A : Machine ops` by closed handler routines and produces a machine
*without* oracle channels. Most textbook reductions are instead PRF/MAC/signature adversaries
`B : Machine ops'` that answer `A`'s queries by **forwarding them to their own challenger** and use
the answers. This file provides a proven kit for the relaying case, where `A`'s channels are
`B`'s channels (each query of `A` is forwarded unchanged and its answer returned unchanged), with
a finite-state **monitor** of what `A` writes and a final **finisher** that makes one query of its
own and writes `B`'s output. It is what Theorem 6.2's PRF adversary (Boneh–Shoup, Section 6.3)
does, and the pattern of every "forward the oracle, then check the forgery with one more query"
reduction with fixed-length data.

## The relay specification (`Spec ops`)

Finite automata (`Fintype` state types), all reading bits:

* `Bf`, one copy per channel: reads the bits `A` writes on that channel's query buffer, and
  restarts at `bf0` after each query of the channel;
* `Ou`: reads the bits `A` writes on its output tape;
* `Hs`: reads the completed queries: a query on `o` whose buffer left `Bf` in state `b` steps it by
  `hsStep o b`;
* the finisher: from `μf = (ou, hs)` it **flushes** channel `ch` (submits whatever `A` left in
  its buffer and ignores the answer, since query buffers are append-only), writes and submits
  `qWord μf` (at most `qLen` bits) on `ch`, runs the automaton `An` from `anInit μf` on the
  answer, and writes `oWord a` (at most `oLen` bits) for its final state `a`.

`WordLe n` (words of at most `n` bits, with a `Fintype` instance) and `recStep n` (record the first
`n` bits; `recRun`) are reusable automaton states.

## The machine (`relayPTM P M T w₀`, `relay P A w₀ La`)

`A.tapes + 3` work tapes: `A`'s work tapes, one blank track, a unary clock, a flag. States
`DState ⊕ (SimS ⊕ FinS)`:

1. **clock preparation**: the core's digit-counter preparation `Compose.DigitPrep.dprepTM` (with
   `A`'s work tapes and the extra track as counter tracks) writes a clock of `T = A.time` cells
   with `h + 6` states, `h ≤ Nat.size T` (so the description stays linear in `cost A`);
2. **simulation**: state `((q, ip), (μ, tick))`: `A`'s state, `A`'s *virtual* input head on the
   fixed word `w₀` (kept in the control; `B`'s own input is ignored), the monitor, and a flag for
   the clock tick owed by a query. Each step of `A` checks the clock, then performs `A`'s
   instruction with `B`'s own channels (`.step` with the same channel writes and answer-head
   moves, or `.query o` on `B`'s channel `o`), moves the clock (a query pays its tick in the
   next step), and updates the monitor; `A`'s output bits go to the monitor only. When `A` halts
   or the clock runs out, the finisher starts;
3. **finisher**: flush, write, query, read the answer, emit the output, halt.

## Main results

* **`law_relay`** / **`runWith_relay`** (the output-and-state law): for every oracle
  `O : Fin ops × List Bool → StateT σ PMF (List Bool)` whose answers have at most `La` bits,
  ```
  (relay P A w₀ La).runWith O x s =
    (ProbOracleComp.runWith (histO O)
        (A.machine.runOracleConfigFrom A.time (A.machine.initialConfig w₀)) (s, [])).bind
      fun r => finLaw P O (P.ouRun r.1.tapes.output, P.hsRun r.2.2)
        (r.1.channels P.ch).queryBuffer r.2.1
  ```
  where `histO O` is `O` with its state extended by the list of queries so far, and `finLaw`
  is the flush, the query `qWord`, and `oWord` of the answer automaton. In the style of
  `lawR_embA`: `B` against `O` is `A` against (the history-recording) `O`, then the finisher.
  The simulation (`law_sim`) is by induction on the clock, a query costing two steps of `B`.
* **`runWith_relay_of_flush`**: when the finisher's law does not depend on the leftover buffer
  (e.g. `finLaw_unit`: any oracle with state `Unit`),
  `(relay P A w₀ La).runWith O x s = (A.runWith (histO O) w₀ (s, [])).bind fun r =>
    F (P.ouRun r.1, P.hsRun r.2.2) r.2.1`.
* **`cost_relay_le`** (the cost bound):
  `(relay P A w₀ La).cost ≤ relayFactor P w₀.length La * A.cost`, with
  `relayFactor P wl La = 17 + finTime P La + kDesc P wl` depending only on the specification,
  `|w₀|` and `La` (`time_relay_le`: `time ≤ 10 A.time + 7 + finTime P La`;
  `descLen_relay_le` via the core's `digit_core_aux`; `states_relay`, `tapes_relay`).
* Tools: `runWith_stateMap` (runs against two oracles related by a map of states), `histO`,
  `WordLe`, `recStep`/`recRun`.

## Scope and the open generalization

The kit relays queries unchanged. Reductions whose handlers *transform* queries or keep a
non-finite state (CPA from a PRF, Lamport, hybrid arguments) need handler routines that may
themselves query the host's channels. The interface for those (`FwdRoutine`, `FwdRuns`) is
defined at the end of this file and the inlining theorem for them is the open theorem node
`Foundations.Relay.inlineForward_exists`.
-/

namespace Foundations.Relay

open SigabaNeo Cslib Turing MultiTapeMachine

/-! ### The specification of a relay -/

/-- **A relay specification** for adversaries with `ops` channels: a finite-state *monitor* of the
adversary's emitted symbols, and a finite-state *finisher* that makes one query of its own and
writes the reduction's output.

* `Bf` (one copy per channel) reads the bits the adversary writes on a query buffer; it restarts
  at `bf0` after each query;
* `Ou` reads the bits the adversary writes on its output tape;
* `Hs` reads the completed queries: after a query on channel `o` whose buffer left `Bf` in state
  `b`, it steps by `hsStep o b`;
* the finisher, from `μ = (ou, hs)`, flushes the buffer of channel `ch` (one query whose answer is
  ignored), queries `qWord μ` on `ch`, reads the answer with the automaton `An` started at
  `anInit μ`, and outputs `oWord a` for the final state `a`. -/
structure Spec (ops : ℕ) where
  /-- The states of the buffer automaton. -/
  Bf : Type
  [bfFin : Fintype Bf]
  [bfDec : DecidableEq Bf]
  /-- The start of the buffer automaton. -/
  bf0 : Bf
  /-- A step of the buffer automaton. -/
  bfStep : Bf → Bool → Bf
  /-- The states of the output automaton. -/
  Ou : Type
  [ouFin : Fintype Ou]
  [ouDec : DecidableEq Ou]
  /-- The start of the output automaton. -/
  ou0 : Ou
  /-- A step of the output automaton. -/
  ouStep : Ou → Bool → Ou
  /-- The states of the history automaton. -/
  Hs : Type
  [hsFin : Fintype Hs]
  [hsDec : DecidableEq Hs]
  /-- The start of the history automaton. -/
  hs0 : Hs
  /-- A step of the history automaton: a query on a channel, with the buffer automaton's state. -/
  hsStep : Fin ops → Bf → Hs → Hs
  /-- The channel of the finisher. -/
  ch : Fin ops
  /-- A bound on the finisher's query. -/
  qLen : ℕ
  /-- The finisher's query. -/
  qWord : Ou × Hs → List Bool
  qWord_le : ∀ μ, (qWord μ).length ≤ qLen
  /-- The states of the answer automaton. -/
  An : Type
  [anFin : Fintype An]
  [anDec : DecidableEq An]
  /-- The start of the answer automaton. -/
  anInit : Ou × Hs → An
  /-- A step of the answer automaton. -/
  anStep : An → Bool → An
  /-- A bound on the output. -/
  oLen : ℕ
  /-- The output, from the final state of the answer automaton. -/
  oWord : An → List Bool
  oWord_le : ∀ a, (oWord a).length ≤ oLen

attribute [instance] Spec.bfFin Spec.bfDec Spec.ouFin Spec.ouDec Spec.hsFin Spec.hsDec
  Spec.anFin Spec.anDec

variable {ops : ℕ} (P : Spec ops)

namespace Spec

/-- The monitor: the buffer automata, the output automaton, the history automaton. -/
abbrev Mon : Type := (Fin ops → P.Bf) × P.Ou × P.Hs

/-- The start of the monitor. -/
def mon0 : P.Mon := (fun _ => P.bf0, P.ou0, P.hs0)

/-- The buffer automaton on a word. -/
def bfRun (w : List Bool) : P.Bf := w.foldl P.bfStep P.bf0

/-- The output automaton on a word. -/
def ouRun (w : List Bool) : P.Ou := w.foldl P.ouStep P.ou0

/-- The history automaton on a list of queries. -/
def hsRun (h : List (Fin ops × List Bool)) : P.Hs :=
  h.foldl (fun H q => P.hsStep q.1 (P.bfRun q.2) H) P.hs0

/-- The answer automaton on a word. -/
def anRun (a : P.An) (w : List Bool) : P.An := w.foldl P.anStep a

/-- The monitor after an ordinary step writing `sy` on the query buffers and `out` on the output. -/
def monStep (μ : P.Mon) (sy : Fin ops → Option Bool) (out : Option Bool) : P.Mon :=
  (fun o => match sy o with
    | some b => P.bfStep (μ.1 o) b
    | none => μ.1 o,
   match out with
    | some b => P.ouStep μ.2.1 b
    | none => μ.2.1,
   μ.2.2)

/-- The monitor after a query on `o`. -/
def monQuery (μ : P.Mon) (o : Fin ops) : P.Mon :=
  (Function.update μ.1 o P.bf0, μ.2.1, P.hsStep o (μ.1 o) μ.2.2)

end Spec

/-! ### The machine -/

section Machine

variable {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  (M : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (w₀ : List Bool)

/-- The simulation states: the adversary's state and virtual input head, the monitor, and a flag
for the clock tick owed by a query. -/
abbrev SimS (SA : Type) (w₀ : List Bool) : Type := (SA × Fin (w₀.length + 2)) × (P.Mon × Bool)

/-- The finisher's states: flush / write (`i` bits written), read, emit (`j` bits written). -/
abbrev FinS : Type :=
  ((P.Ou × P.Hs) × (Unit ⊕ Fin (P.qLen + 1))) ⊕ (P.An ⊕ P.An × Fin (P.oLen + 1))

/-- The states: the clock preparation, the simulation, the finisher. -/
abbrev BS (kA : ℕ) (SA : Type) (T : ℕ) (w₀ : List Bool) : Type :=
  Compose.DigitPrep.DState kA T ⊕ (SimS P SA w₀ ⊕ FinS P)

variable {P} {T}

/-- A simulation state. -/
def sSim (q : SA) (ip : Fin (w₀.length + 2)) (μ : P.Mon) : BS P kA SA T w₀ :=
  .inr (.inl ((q, ip), (μ, false)))

/-- The tick owed by a query. -/
def sTick (q : SA) (ip : Fin (w₀.length + 2)) (μ : P.Mon) : BS P kA SA T w₀ :=
  .inr (.inl ((q, ip), (μ, true)))

/-- The flush. -/
def sFlush (μf : P.Ou × P.Hs) : BS P kA SA T w₀ := .inr (.inr (.inl (μf, .inl ())))

/-- Writing the finisher's query, `i` bits written. -/
def sWr (μf : P.Ou × P.Hs) (i : Fin (P.qLen + 1)) : BS P kA SA T w₀ :=
  .inr (.inr (.inl (μf, .inr i)))

/-- Reading the answer. -/
def sRd (a : P.An) : BS P kA SA T w₀ := .inr (.inr (.inr (.inl a)))

/-- Emitting the output, `j` bits written. -/
def sEm (a : P.An) (j : Fin (P.oLen + 1)) : BS P kA SA T w₀ :=
  .inr (.inr (.inr (.inr (a, j))))

/-- The finisher's start from the monitor. -/
def finOf (μ : P.Mon) : BS P kA SA T w₀ := sFlush w₀ (μ.2.1, μ.2.2)

variable (P) (T)

/-- The clock tape. -/
def ck (kA : ℕ) : Fin (kA + 3) := ⟨kA + 1, by omega⟩

/-- The work tape `i` of the adversary. -/
def wt {kA : ℕ} (i : Fin kA) : Fin (kA + 3) := ⟨i.val, by omega⟩

/-- No tape action. -/
def noW (kA : ℕ) : Fin (kA + 3) → Option (Option Bool) × SignType := fun _ => (none, 0)

/-- Move the clock head right. -/
def tickW (kA : ℕ) : Fin (kA + 3) → Option (Option Bool) × SignType :=
  fun j => if j.val = kA + 1 then (none, 1) else (none, 0)

/-- The tape actions of a simulated step: the adversary's work tapes, and a clock tick. -/
def simW {S : Type} (a : Turing.Action kA Bool S) : Fin (kA + 3) → Option (Option Bool) × SignType :=
  fun j => if h : j.val < kA then a.workTapes ⟨j.val, h⟩
    else if j.val = kA + 1 then (none, 1) else (none, 0)

/-- An action that keeps the input head. -/
def mkA {S : Type} (W : Fin (kA + 3) → Option (Option Bool) × SignType) (out : Option Bool)
    (q : Option S) : Turing.Action (kA + 3) Bool S := ⟨0, W, out, q⟩

/-- No channel writes. -/
def noSy : Fin ops → Option Bool := fun _ => none

/-- No answer-head moves. -/
def noMv : Fin ops → SignType := fun _ => 0

/-- The symbol under the virtual input head on the word `w₀`. -/
def vsym (ip : Fin (w₀.length + 2)) : Option Bool :=
  (⟨none, ip, fun _ _ => none, fun _ => 0, []⟩ : Cfg 0 Bool Unit w₀).inputSymbol

/-- The start of the simulation. -/
def ip1 : Fin (w₀.length + 2) := ⟨1, by omega⟩

/-- An instruction of the clock preparation, the halt replaced by the start of the simulation. -/
def liftAct (a : Turing.Action (kA + 3) Bool (Compose.DigitPrep.DState kA T)) :
    Turing.Action (kA + 3) Bool (BS P kA SA T w₀) :=
  ⟨a.inputTape, a.workTapes, a.output,
    some (match a.state with
      | some d => .inl d
      | none => sSim w₀ M.initial (ip1 w₀) P.mon0)⟩

/-- A step of the simulation in state `(q, ip, μ)`, the coin `bit`. -/
def simTr (q : SA) (ip : Fin (w₀.length + 2)) (μ : P.Mon) (w : Fin (kA + 3) → Option Bool)
    (ans : Fin ops → Option Bool) (bit : Bool) :
    MultiTapeMachine.Action (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) :=
  if w (ck kA) ≠ some true then .step (mkA (noW kA) none (some (finOf w₀ μ))) noSy noMv
  else match M.tr q (vsym w₀ ip) (fun i => w (wt i)) ans bit with
    | .step a sy mv => .step (mkA (simW a) none (some (match a.state with
        | some q' => sSim w₀ q' (moveInputPos ip a.inputTape) (P.monStep μ sy a.output)
        | none => finOf w₀ (P.monStep μ sy a.output)))) sy mv
    | .query o nx => .query o (sTick w₀ nx ip (P.monQuery μ o))

/-- Writing bit `i` of the finisher's query. -/
def wrTr (μf : P.Ou × P.Hs) (i : Fin (P.qLen + 1)) :
    MultiTapeMachine.Action (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) :=
  if h : i.val < (P.qWord μf).length then
    .step (mkA (noW kA) none (some (sWr w₀ μf ⟨i.val + 1, by
      have := P.qWord_le μf; omega⟩)))
      (fun o => if o = P.ch then some ((P.qWord μf)[i.val]) else none) noMv
  else .query P.ch (sRd w₀ (P.anInit μf))

/-- Reading the answer. -/
def rdTr (a : P.An) (ans : Fin ops → Option Bool) :
    MultiTapeMachine.Action (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) :=
  match ans P.ch with
  | some b => .step (mkA (noW kA) none (some (sRd w₀ (P.anStep a b)))) noSy
      (fun o => if o = P.ch then 1 else 0)
  | none => .step (mkA (noW kA) none (some (sEm w₀ a 0))) noSy noMv

/-- Emitting bit `j` of the output. -/
def emTr (a : P.An) (j : Fin (P.oLen + 1)) :
    MultiTapeMachine.Action (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) :=
  if h : j.val < (P.oWord a).length then
    .step (mkA (noW kA) (some ((P.oWord a)[j.val])) (some (sEm w₀ a ⟨j.val + 1, by
      have := P.oWord_le a; omega⟩))) noSy noMv
  else .step (mkA (noW kA) none none) noSy noMv

/-- The transitions. -/
def trB (q : BS P kA SA T w₀) (w : Fin (kA + 3) → Option Bool) (ans : Fin ops → Option Bool)
    (bit : Bool) : MultiTapeMachine.Action (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) :=
  match q with
  | .inl d => .step (liftAct P M T w₀ (Compose.DigitPrep.dAct kA T d w)) noSy noMv
  | .inr (.inl ((q, ip), (μ, false))) => simTr P M T w₀ q ip μ w ans bit
  | .inr (.inl ((q, ip), (μ, true))) => .step (mkA (tickW kA) none (some (sSim w₀ q ip μ))) noSy noMv
  | .inr (.inr (.inl (μf, .inl _))) => .query P.ch (sWr w₀ μf 0)
  | .inr (.inr (.inl (μf, .inr i))) => wrTr P T w₀ μf i
  | .inr (.inr (.inr (.inl a))) => rdTr P T w₀ a ans
  | .inr (.inr (.inr (.inr (a, j)))) => emTr P T w₀ a j

/-- **The relay machine**: prepare a clock of `T` cells, run `M` on the virtual input `w₀` with its
channels relayed to the machine's own channels under the clock while the monitor reads its
emitted symbols, then run the finisher. -/
def relayPTM : MultiTapePTM (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) where
  initial := .inl (Compose.DigitPrep.dprepTM kA T).initial
  tr q _ w ans := fun bit => trB P M T w₀ q w ans bit

end Machine


/-! ### Generic laws of oracle machines -/

section Generic

variable {k : ℕ} {S Ob σ : Type} [DecidableEq Ob] {input : List Bool}
  (Mc : MultiTapePTM k Bool S Ob) (oracle : Ob × List Bool → StateT σ PMF (List Bool))

/-- A query step whose instruction does not depend on the coin. -/
theorem law_succ_query (n : ℕ) (cfg : Config k Bool S Ob input) (s : σ) {q : S}
    (hq : cfg.tapes.state = some q) {o : Ob} {nx : S}
    (htr : ∀ bit, Mc.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit =
      .query o nx) :
    ProbOracleComp.runWith oracle (Mc.runOracleConfigFrom (n + 1) cfg) s =
      (oracle (o, (cfg.channels o).queryBuffer) s).bind (fun r =>
        ProbOracleComp.runWith oracle (Mc.runOracleConfigFrom n (cfg.receive o nx r.1)) r.2) := by
  rw [SigabaNeo.law_succ_live Mc oracle n cfg s hq]
  simp only [htr, SigabaNeo.stepLaw]
  exact PMF.bind_const _ _

end Generic

/-! ### The finisher -/

section Finisher

variable {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  (M : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (w₀ : List Bool)
  {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

/-- The law of the relay machine after `N` steps from `c`, against the oracle `O`. -/
noncomputable def lawB (N : ℕ) (c : Config (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) x) (s : σ) :
    PMF (Config (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) x × σ) :=
  ProbOracleComp.runWith O ((relayPTM P M T w₀).runOracleConfigFrom N c) s

/-- A configuration of the finisher: the tapes of `base`, the state `q`, the channels `chs`, the
output `out`. -/
def fcfg (base : Cfg (kA + 3) Bool (BS P kA SA T w₀) x) (q : BS P kA SA T w₀)
    (chs : Fin ops → Channel Bool) (out : List Bool) :
    Config (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) x :=
  ⟨⟨some q, base.inputPos, base.workTapes, base.workTapePos, out⟩, chs⟩

variable {P} {M} {T} {w₀}

theorem fcfg_step (base : Cfg (kA + 3) Bool (BS P kA SA T w₀) x) (q q' : BS P kA SA T w₀)
    (chs : Fin ops → Channel Bool) (out : List Bool) (o : Option Bool)
    (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    (fcfg P T w₀ base q chs out).step (mkA (noW kA) o (some q')) sy mv =
      fcfg P T w₀ base q' (fun c => ⟨(chs c).queryBuffer ++ (sy c).toList, (chs c).answer,
        (chs c).answerPos + mv c⟩) (out ++ o.toList) := by
  refine Config.ext ?_ rfl
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [fcfg, Config.step, Turing.Action.apply, mkA]
  · funext i; simp [fcfg, Config.step, Turing.Action.apply, mkA, noW]
  · funext i; simp [fcfg, Config.step, Turing.Action.apply, mkA, noW]

theorem chs_noop (chs : Fin ops → Channel Bool) :
    (fun c => (⟨(chs c).queryBuffer ++ (noSy c : Option Bool).toList, (chs c).answer,
      (chs c).answerPos + ((noMv c : SignType) : ℤ)⟩ : Channel Bool)) = chs := by
  funext c; simp [noSy, noMv]

theorem fcfg_step0 (base : Cfg (kA + 3) Bool (BS P kA SA T w₀) x) (q q' : BS P kA SA T w₀)
    (chs : Fin ops → Channel Bool) (out : List Bool) (o : Option Bool) :
    (fcfg P T w₀ base q chs out).step (mkA (noW kA) o (some q')) noSy noMv =
      fcfg P T w₀ base q' chs (out ++ o.toList) := by
  rw [fcfg_step, chs_noop]

/-- **Emitting the output**, then halting. -/
theorem law_emit (a : P.An) (base : Cfg (kA + 3) Bool (BS P kA SA T w₀) x)
    (chs : Fin ops → Channel Bool) (o₀ : List Bool) (s : σ) :
    ∀ r (j : Fin (P.oLen + 1)), j.val + r = (P.oWord a).length → ∀ out,
      out = o₀ ++ (P.oWord a).take j.val → ∀ n,
      lawB P M T w₀ O (r + 1 + n) (fcfg P T w₀ base (sEm w₀ a j) chs out) s =
        PMF.pure (⟨⟨none, base.inputPos, base.workTapes, base.workTapePos, o₀ ++ P.oWord a⟩,
          chs⟩, s) := by
  intro r
  induction r with
  | zero =>
    intro j hj out hout n
    have hj' : ¬ j.val < (P.oWord a).length := by omega
    unfold lawB
    rw [show 0 + 1 + n = n + 1 by omega, SigabaNeo.law_succ_det _ _ n _ s rfl
      (action := mkA (noW kA) none none) (symbol := noSy) (move := noMv)
      (fun bit => by
        change emTr P T w₀ a j = _
        rw [emTr, dif_neg hj'])]
    rw [SigabaNeo.law_halted _ _ _ _ _ rfl]
    congr 2
    refine Config.ext ?_ (chs_noop chs)
    refine Cfg.ext rfl ?_ ?_ ?_ ?_
    · simp [fcfg, Config.step, Turing.Action.apply, mkA]
    · funext i; simp [fcfg, Config.step, Turing.Action.apply, mkA, noW]
    · funext i; simp [fcfg, Config.step, Turing.Action.apply, mkA, noW]
    · simp [fcfg, Config.step, Turing.Action.apply, mkA, hout, show j.val = (P.oWord a).length by omega]
  | succ r ih =>
    intro j hj out hout n
    have hj' : j.val < (P.oWord a).length := by omega
    unfold lawB
    rw [show r + 1 + 1 + n = (r + 1 + n) + 1 by omega,
      SigabaNeo.law_succ_det _ _ (r + 1 + n) _ s rfl
      (action := mkA (noW kA) (some ((P.oWord a)[j.val])) (some (sEm w₀ a ⟨j.val + 1, by
        have := P.oWord_le a; omega⟩))) (symbol := noSy) (move := noMv)
      (fun bit => by
        change emTr P T w₀ a j = _
        rw [emTr, dif_pos hj']), fcfg_step0]
    exact ih ⟨j.val + 1, _⟩ (by simp; omega) _
      (by rw [hout, List.append_assoc, List.take_succ_eq_append_getElem hj']; rfl) n


/-- **Reading the answer** of channel `ch` from position `i`. -/
theorem law_read (base : Cfg (kA + 3) Bool (BS P kA SA T w₀) x) (o₀ : List Bool) (s : σ)
    (oth : Fin ops → Channel Bool) (ans : List Bool) :
    ∀ r (a : P.An) (i : ℕ), i + r = ans.length → ∀ n,
      lawB P M T w₀ O (r + 1 + n)
          (fcfg P T w₀ base (sRd w₀ a) (Function.update oth P.ch ⟨[], ans, i⟩) o₀) s =
        lawB P M T w₀ O n (fcfg P T w₀ base (sEm w₀ (P.anRun a (ans.drop i)) 0)
          (Function.update oth P.ch ⟨[], ans, ans.length⟩) o₀) s := by
  intro r
  induction r with
  | zero =>
    intro a i hi n
    have hsym : (Function.update oth P.ch (⟨[], ans, i⟩ : Channel Bool) P.ch).answerSymbol = none := by
      simp [Channel.answerSymbol, show i = ans.length by omega]
    unfold lawB
    rw [show 0 + 1 + n = n + 1 by omega, SigabaNeo.law_succ_det _ _ n _ s rfl
      (action := mkA (noW kA) none (some (sEm w₀ a 0))) (symbol := noSy) (move := noMv)
      (fun bit => by
        change rdTr P T w₀ a _ = _
        simp only [rdTr, Config.answerSymbols, fcfg]
        rw [hsym]), fcfg_step0]
    simp [show i = ans.length by omega, Spec.anRun]
  | succ r ih =>
    intro a i hi n
    have hlt : i < ans.length := by omega
    have hsym : (Function.update oth P.ch (⟨[], ans, i⟩ : Channel Bool) P.ch).answerSymbol =
        some ans[i] := by
      simp [Channel.answerSymbol, List.getElem?_eq_getElem hlt]
    unfold lawB
    rw [show r + 1 + 1 + n = (r + 1 + n) + 1 by omega,
      SigabaNeo.law_succ_det _ _ (r + 1 + n) _ s rfl
      (action := mkA (noW kA) none (some (sRd w₀ (P.anStep a ans[i])))) (symbol := noSy)
      (move := fun o => if o = P.ch then 1 else 0)
      (fun bit => by
        change rdTr P T w₀ a _ = _
        simp only [rdTr, Config.answerSymbols, fcfg]
        rw [hsym]), fcfg_step]
    have hch : (fun c => (⟨((Function.update oth P.ch (⟨[], ans, i⟩ : Channel Bool)) c).queryBuffer ++
        (noSy c : Option Bool).toList,
        ((Function.update oth P.ch (⟨[], ans, i⟩ : Channel Bool)) c).answer,
        ((Function.update oth P.ch (⟨[], ans, i⟩ : Channel Bool)) c).answerPos +
          (((if c = P.ch then 1 else 0 : SignType)) : ℤ)⟩ : Channel Bool)) =
        Function.update oth P.ch ⟨[], ans, ((i + 1 : ℕ) : ℤ)⟩ := by
      funext c
      by_cases hc : c = P.ch
      · subst hc; simp [noSy]
      · simp [hc, noSy]
    rw [hch, Option.toList_none, List.append_nil]
    have e := ih (P.anStep a ans[i]) (i + 1) (by omega) n
    unfold lawB at e
    rw [e]
    congr 4
    simp only [Spec.anRun]
    rw [List.drop_eq_getElem_cons hlt, List.foldl_cons]

/-- **Writing the finisher's query** on channel `ch` from bit `i`, then submitting it. -/
theorem law_write (base : Cfg (kA + 3) Bool (BS P kA SA T w₀) x) (o₀ : List Bool) (s : σ)
    (oth : Fin ops → Channel Bool) (μf : P.Ou × P.Hs) (ans0 : List Bool) (p0 : ℤ) :
    ∀ r (i : Fin (P.qLen + 1)), i.val + r = (P.qWord μf).length → ∀ n,
      lawB P M T w₀ O (r + 1 + n) (fcfg P T w₀ base (sWr w₀ μf i)
          (Function.update oth P.ch ⟨(P.qWord μf).take i.val, ans0, p0⟩) o₀) s =
        (O (P.ch, P.qWord μf) s).bind (fun r' => lawB P M T w₀ O n (fcfg P T w₀ base
          (sRd w₀ (P.anInit μf)) (Function.update oth P.ch ⟨[], r'.1, 0⟩) o₀) r'.2) := by
  intro r
  induction r generalizing ans0 p0 with
  | zero =>
    intro i hi n
    have hi' : ¬ i.val < (P.qWord μf).length := by omega
    unfold lawB
    rw [show 0 + 1 + n = n + 1 by omega, law_succ_query _ _ n _ s rfl (o := P.ch)
      (nx := sRd w₀ (P.anInit μf))
      (fun bit => by
        change wrTr P T w₀ μf i = _
        rw [wrTr, dif_neg hi'])]
    have hq : ((fcfg P T w₀ base (sWr w₀ μf i)
        (Function.update oth P.ch ⟨(P.qWord μf).take i.val, ans0, p0⟩) o₀).channels P.ch).queryBuffer =
        P.qWord μf := by
      simp [fcfg, show i.val = (P.qWord μf).length by omega]
    rw [hq]
    refine congrArg _ (funext fun r' => ?_)
    congr 2
    refine Config.ext rfl ?_
    simp [fcfg, Config.receive]
  | succ r ih =>
    intro i hi n
    have hi' : i.val < (P.qWord μf).length := by omega
    unfold lawB
    rw [show r + 1 + 1 + n = (r + 1 + n) + 1 by omega,
      SigabaNeo.law_succ_det _ _ (r + 1 + n) _ s rfl
      (action := mkA (noW kA) none (some (sWr w₀ μf ⟨i.val + 1, by
        have := P.qWord_le μf; omega⟩)))
      (symbol := fun o => if o = P.ch then some ((P.qWord μf)[i.val]) else none) (move := noMv)
      (fun bit => by
        change wrTr P T w₀ μf i = _
        rw [wrTr, dif_pos hi']), fcfg_step]
    have hch : (fun c => (⟨((Function.update oth P.ch
          (⟨(P.qWord μf).take i.val, ans0, p0⟩ : Channel Bool)) c).queryBuffer ++
        ((if c = P.ch then some ((P.qWord μf)[i.val]) else none : Option Bool)).toList,
        ((Function.update oth P.ch (⟨(P.qWord μf).take i.val, ans0, p0⟩ : Channel Bool)) c).answer,
        ((Function.update oth P.ch (⟨(P.qWord μf).take i.val, ans0, p0⟩ : Channel Bool)) c).answerPos +
          ((noMv c : SignType) : ℤ)⟩ : Channel Bool)) =
        Function.update oth P.ch ⟨(P.qWord μf).take (i.val + 1), ans0, p0⟩ := by
      funext c
      by_cases hc : c = P.ch
      · subst hc
        simp only [Function.update_self, ite_true, Option.toList_some, noMv, SignType.coe_zero,
          add_zero, List.take_succ_eq_append_getElem hi']
      · simp [hc, noMv]
    rw [hch, Option.toList_none, List.append_nil]
    have e := ih ans0 p0 ⟨i.val + 1, by have := P.qWord_le μf; omega⟩ (by simp; omega) n
    unfold lawB at e
    exact e

/-- **The flush**: submit the leftover buffer of channel `ch`. -/
theorem law_flush (base : Cfg (kA + 3) Bool (BS P kA SA T w₀) x) (o₀ : List Bool) (s : σ)
    (chs : Fin ops → Channel Bool) (μf : P.Ou × P.Hs) (n : ℕ) :
    lawB P M T w₀ O (n + 1) (fcfg P T w₀ base (sFlush w₀ μf) chs o₀) s =
      (O (P.ch, (chs P.ch).queryBuffer) s).bind (fun r => lawB P M T w₀ O n
        (fcfg P T w₀ base (sWr w₀ μf 0) (Function.update chs P.ch ⟨[], r.1, 0⟩) o₀) r.2) := by
  unfold lawB
  rw [law_succ_query _ _ n _ s rfl (o := P.ch) (nx := sWr w₀ μf 0) (fun bit => rfl)]
  rfl

variable (P)

/-- The law of the finisher from the leftover buffer `b` of channel `ch`: the flush, the query
`qWord μf`, and the output of the answer automaton. -/
noncomputable def finLaw (μf : P.Ou × P.Hs) (b : List Bool) (s : σ) : PMF (List Bool × σ) :=
  (O (P.ch, b) s).bind fun r1 => (O (P.ch, P.qWord μf) r1.2).map fun r2 =>
    (P.oWord (P.anRun (P.anInit μf) r2.1), r2.2)

/-- The clock of the finisher, for answers of at most `La` bits. -/
def finTime (La : ℕ) : ℕ := P.qLen + La + P.oLen + 4

variable {P}

/-- **The finisher**: from the flush with the monitor's result `μf` and an empty output, the
output and the oracle state after at least `finTime La` steps are distributed as `finLaw`. -/
theorem law_fin (La : ℕ) (hLa : ∀ q s, ∀ r ∈ (O q s).support, r.1.length ≤ La)
    (base : Cfg (kA + 3) Bool (BS P kA SA T w₀) x) (μf : P.Ou × P.Hs)
    (chs : Fin ops → Channel Bool) (s : σ) (N : ℕ) (hN : finTime P La ≤ N) :
    (lawB P M T w₀ O N (fcfg P T w₀ base (sFlush w₀ μf) chs []) s).map
        (fun r => (r.1.tapes.output, r.2)) =
      finLaw P O μf (chs P.ch).queryBuffer s := by
  have hq := P.qWord_le μf
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by unfold finTime at hN; omega⟩
  rw [law_flush, PMF.map_bind]
  unfold finLaw
  refine congrArg _ (funext fun r1 => ?_)
  have e1 := law_write (M := M) O base [] r1.2 (Function.update chs P.ch ⟨[], r1.1, 0⟩) μf r1.1 0
    (P.qWord μf).length 0 (by simp) (n - ((P.qWord μf).length + 1))
  simp only [Function.update_idem] at e1
  have hupd : Function.update chs P.ch (⟨(P.qWord μf).take (0 : Fin (P.qLen + 1)).val, r1.1, 0⟩ :
      Channel Bool) = Function.update chs P.ch ⟨[], r1.1, 0⟩ := by simp
  rw [hupd, show (P.qWord μf).length + 1 + (n - ((P.qWord μf).length + 1)) = n by
    unfold finTime at hN; omega] at e1
  rw [e1, PMF.map_bind, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r2 hr2 => ?_
  have hl := hLa _ _ r2 hr2
  have e2 := law_read (M := M) O base [] r2.2 (Function.update chs P.ch ⟨[], r1.1, 0⟩) r2.1
    r2.1.length (P.anInit μf) 0 (by simp) (n - ((P.qWord μf).length + 1) - (r2.1.length + 1))
  simp only [Function.update_idem, Nat.cast_zero] at e2
  rw [show r2.1.length + 1 + (n - ((P.qWord μf).length + 1) - (r2.1.length + 1)) =
    n - ((P.qWord μf).length + 1) by unfold finTime at hN; omega] at e2
  rw [e2]
  have ho := P.oWord_le (P.anRun (P.anInit μf) (List.drop 0 r2.1))
  have e3 := law_emit (M := M) O (P.anRun (P.anInit μf) (List.drop 0 r2.1)) base
    (Function.update chs P.ch ⟨[], r2.1, r2.1.length⟩) [] r2.2
    (P.oWord (P.anRun (P.anInit μf) (List.drop 0 r2.1))).length 0 (by simp) [] (by simp)
    (n - ((P.qWord μf).length + 1) - (r2.1.length + 1) -
      ((P.oWord (P.anRun (P.anInit μf) (List.drop 0 r2.1))).length + 1))
  rw [show (P.oWord (P.anRun (P.anInit μf) (List.drop 0 r2.1))).length + 1 +
    (n - ((P.qWord μf).length + 1) - (r2.1.length + 1) -
      ((P.oWord (P.anRun (P.anInit μf) (List.drop 0 r2.1))).length + 1)) =
    n - ((P.qWord μf).length + 1) - (r2.1.length + 1) by unfold finTime at hN; omega] at e3
  rw [e3, PMF.pure_map]
  simp

end Finisher


/-! ### The simulation -/

section Sim

variable {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  (M : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (w₀ : List Bool)
  {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

/-- **The history oracle**: `O`, its state extended by the list of the queries made so far. -/
noncomputable def histO : Fin ops × List Bool → StateT (σ × List (Fin ops × List Bool)) PMF (List Bool) :=
  fun q sh => (O q sh.1).map fun r => (r.1, (r.2, sh.2 ++ [q]))

variable {M} {w₀}

/-- The monitor of a configuration of `M` with the history `h`. -/
def monOf (c : Config kA Bool SA (Fin ops) w₀) (h : List (Fin ops × List Bool)) : P.Mon :=
  (fun o => P.bfRun (c.channels o).queryBuffer, P.ouRun c.tapes.output, P.hsRun h)

variable {P} {T}

/-- The tapes of the relay machine during the simulation: the work tapes of `c`, a blank track,
the clock, the flag of the preparation. -/
def simF (T : ℕ) (c : Config kA Bool SA (Fin ops) w₀) (j : Fin (kA + 3)) : ℤ → Option Bool :=
  if h : j.val < kA then c.tapes.workTapes ⟨j.val, h⟩
  else if j.val = kA + 1 then Compose.clkW (T + 1)
  else if j.val = kA then fun _ => none
  else Compose.flagTape

/-- The heads: those of `c`, the clock head with `n` cells left. -/
def simP (c : Config kA Bool SA (Fin ops) w₀) (n : ℕ) (j : Fin (kA + 3)) : ℤ :=
  if h : j.val < kA then c.tapes.workTapePos ⟨j.val, h⟩
  else if j.val = kA + 1 then 1 - (n : ℤ) else 0

/-- A configuration of the relay machine in the state `st` simulating `c`, with `n` clock cells
left. -/
def embS (st : BS P kA SA T w₀) (c : Config kA Bool SA (Fin ops) w₀) (n : ℕ) :
    Config (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) x :=
  ⟨⟨some st, ip1 x, simF T c, simP c n, []⟩, c.channels⟩

/-- The state simulating `c` with the monitor `μ` (the finisher once `c` has halted). -/
def stOf (c : Config kA Bool SA (Fin ops) w₀) (μ : P.Mon) : BS P kA SA T w₀ :=
  match c.tapes.state with
  | some q => sSim w₀ q c.tapes.inputPos μ
  | none => finOf w₀ μ

theorem symbols_wt (st : BS P kA SA T w₀) (c : Config kA Bool SA (Fin ops) w₀) (n : ℕ)
    (i : Fin kA) :
    (embS (x := x) st c n).tapes.workTapeSymbols (wt i) = c.tapes.workTapeSymbols i := by
  simp [embS, Cfg.workTapeSymbols, simF, simP, wt]

theorem symbols_ck (st : BS P kA SA T w₀) (c : Config kA Bool SA (Fin ops) w₀) (n : ℕ) :
    (embS (x := x) st c n).tapes.workTapeSymbols (ck kA) = Compose.clkW (T + 1) (1 - (n : ℤ)) := by
  simp [embS, Cfg.workTapeSymbols, simF, simP, ck]

theorem vsym_eq (c : Config kA Bool SA (Fin ops) w₀) :
    vsym w₀ c.tapes.inputPos = c.tapes.inputSymbol :=
  Inline.inputSymbol_congr rfl

/-- A simulated ordinary step. -/
theorem embS_step (st st' : BS P kA SA T w₀) (c : Config kA Bool SA (Fin ops) w₀) (n : ℕ)
    (a : Turing.Action kA Bool SA) (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    (embS (x := x) st c (n + 1)).step (mkA (simW a) none (some st')) sy mv =
      embS st' (c.step a sy mv) n := by
  refine Config.ext ?_ rfl
  refine Cfg.ext rfl (by simp [embS, Config.step, Turing.Action.apply, mkA]) ?_ ?_
    (by simp [embS, Config.step, Turing.Action.apply, mkA])
  · funext j
    simp only [embS, Config.step, Turing.Action.apply, mkA, simW, simF, simP]
    by_cases h : j.val < kA
    · simp only [h, dite_true]
    · simp only [h, dite_false]
      by_cases h1 : j.val = kA + 1 <;> simp [h1]
  · funext j
    simp only [embS, Config.step, Turing.Action.apply, mkA, simW, simF, simP]
    by_cases h : j.val < kA
    · simp [h]
    · by_cases h1 : j.val = kA + 1 <;> simp [h, h1]; omega

/-- The tick owed by a query. -/
theorem embS_tick (st st' : BS P kA SA T w₀) (c : Config kA Bool SA (Fin ops) w₀) (n : ℕ) :
    (embS (x := x) st c (n + 1)).step (mkA (tickW kA) none (some st')) noSy noMv =
      embS st' c n := by
  refine Config.ext ?_ (chs_noop _)
  refine Cfg.ext rfl (by simp [embS, Config.step, Turing.Action.apply, mkA]) ?_ ?_
    (by simp [embS, Config.step, Turing.Action.apply, mkA])
  · funext j
    simp only [embS, Config.step, Turing.Action.apply, mkA, tickW]
    split_ifs <;> rfl
  · funext j
    simp only [embS, Config.step, Turing.Action.apply, mkA, tickW, simP]
    by_cases h : j.val < kA
    · have h1 : j.val ≠ kA + 1 := by omega
      simp [h, h1]
    · by_cases h1 : j.val = kA + 1 <;> simp [h, h1]; omega

/-- A query, before the tick. -/
theorem embS_receive (st : BS P kA SA T w₀) (c : Config kA Bool SA (Fin ops) w₀) (n : ℕ)
    (o : Fin ops) (nx : BS P kA SA T w₀) (q' : SA) (a : List Bool) :
    (embS (x := x) st c n).receive o nx a =
      ⟨⟨some nx, ip1 x, simF T (c.receive o q' a), simP (c.receive o q' a) n, []⟩,
        (c.receive o q' a).channels⟩ := by
  refine Config.ext ?_ rfl
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext j; simp [embS, Config.receive, simF]
  · funext j; simp [embS, Config.receive, simP]

theorem monOf_step (c : Config kA Bool SA (Fin ops) w₀) (h : List (Fin ops × List Bool))
    (a : Turing.Action kA Bool SA) (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    P.monStep (monOf P c h) sy a.output = monOf P (c.step a sy mv) h := by
  unfold Spec.monStep monOf Spec.bfRun Spec.ouRun
  refine Prod.ext (funext fun o => ?_) (Prod.ext ?_ rfl)
  · simp only [Config.step]
    rcases sy o with _ | b <;> simp
  · simp only [Config.step, Turing.Action.apply]
    rcases a.output with _ | b <;> simp

theorem monOf_receive (c : Config kA Bool SA (Fin ops) w₀) (h : List (Fin ops × List Bool))
    (o : Fin ops) (q' : SA) (a : List Bool) :
    P.monQuery (monOf P c h) o =
      monOf P (c.receive o q' a) (h ++ [(o, (c.channels o).queryBuffer)]) := by
  unfold Spec.monQuery monOf Spec.hsRun
  refine Prod.ext (funext fun o' => ?_) (Prod.ext rfl ?_)
  · by_cases ho : o' = o
    · subst ho; simp [Config.receive, Spec.bfRun]
    · simp [Config.receive, Function.update_of_ne ho]
  · simp [List.foldl_append]

theorem stOf_step (c : Config kA Bool SA (Fin ops) w₀) (μ : P.Mon) (a : Turing.Action kA Bool SA)
    (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    (match a.state with
      | some q' => sSim w₀ q' (moveInputPos c.tapes.inputPos a.inputTape) μ
      | none => finOf w₀ μ : BS P kA SA T w₀) = stOf (c.step a sy mv) μ := by
  unfold stOf
  simp only [Config.step, Turing.Action.apply]

end Sim


/-! ### Correctness of the simulation -/

section SimLaw

variable {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  {M : MultiTapePTM kA Bool SA (Fin ops)} {T : ℕ} {w₀ : List Bool}
  {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

theorem embS_eq_fcfg (st : BS P kA SA T w₀) (c : Config kA Bool SA (Fin ops) w₀) (n : ℕ) :
    embS (x := x) st c n = fcfg P T w₀ (embS (x := x) st c n).tapes st c.channels [] := rfl

/-- The instruction of the relay machine in a simulation state with a live clock. -/
theorem tr_sim (st : BS P kA SA T w₀) (c : Config kA Bool SA (Fin ops) w₀) (q : SA) (μ : P.Mon)
    (n : ℕ) (hn : n + 1 ≤ T) (inp : Option Bool) (bit : Bool) :
    (relayPTM P M T w₀).tr (sSim w₀ q c.tapes.inputPos μ) inp
        (embS (x := x) st c (n + 1)).tapes.workTapeSymbols
        (embS (x := x) st c (n + 1)).answerSymbols bit =
      match M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | .step a sy mv => .step (mkA (simW a) none (some (match a.state with
          | some q' => sSim w₀ q' (moveInputPos c.tapes.inputPos a.inputTape) (P.monStep μ sy a.output)
          | none => finOf w₀ (P.monStep μ sy a.output)))) sy mv
      | .query o nx => .query o (sTick w₀ nx c.tapes.inputPos (P.monQuery μ o)) := by
  have hclk : ¬ (embS (x := x) st c (n + 1)).tapes.workTapeSymbols (ck kA) ≠ some true := by
    rw [symbols_ck]
    simp only [Compose.clkW, ne_eq, not_not, ite_eq_left_iff, not_and, not_le, reduceCtorEq,
      imp_false, Classical.not_imp, not_lt]
    push_cast
    omega
  have h1 : (fun i => (embS (x := x) st c (n + 1)).tapes.workTapeSymbols (wt i)) =
      c.tapes.workTapeSymbols := funext (symbols_wt st c (n + 1))
  change simTr P M T w₀ q c.tapes.inputPos μ _ _ bit = _
  rw [simTr, if_neg hclk, vsym_eq, h1]
  rfl

/-- **A halted simulated machine**: the finisher runs. -/
theorem law_sim_halted (La : ℕ) (hLa : ∀ q s, ∀ r ∈ (O q s).support, r.1.length ≤ La)
    (c : Config kA Bool SA (Fin ops) w₀) (hc : c.tapes.state = none)
    (h : List (Fin ops × List Bool)) (s : σ) (n N : ℕ) (hN : finTime P La ≤ N) :
    (lawB P M T w₀ O N (embS (x := x) (stOf c (monOf P c h)) c n) s).map
        (fun r => (r.1.tapes.output, r.2)) =
      (ProbOracleComp.runWith (histO O) (M.runOracleConfigFrom n c) (s, h)).bind
        (fun r => finLaw P O (P.ouRun r.1.tapes.output, P.hsRun r.2.2)
          (r.1.channels P.ch).queryBuffer r.2.1) := by
  rw [SigabaNeo.law_halted _ _ _ _ _ hc, PMF.pure_bind]
  have hst : stOf (T := T) c (monOf P c h) = sFlush w₀ (P.ouRun c.tapes.output, P.hsRun h) := by
    simp [stOf, hc, finOf, monOf]
  rw [hst, embS_eq_fcfg]
  exact law_fin O La hLa _ _ _ s N hN

/-- **Correctness of the simulation.** From the image of a configuration `c` of `M` with `n ≤ T`
clock cells left (and the monitor of `c` with the history `h`), at least `2 n + 1 + finTime`
steps of the relay machine against `O` give the output and the oracle state of `M` run for `n`
steps against the history oracle, followed by the finisher. -/
theorem law_sim (La : ℕ) (hLa : ∀ q s, ∀ r ∈ (O q s).support, r.1.length ≤ La) :
    ∀ n (c : Config kA Bool SA (Fin ops) w₀) (h : List (Fin ops × List Bool)) (s : σ), n ≤ T →
      ∀ N, 2 * n + 1 + finTime P La ≤ N →
      (lawB P M T w₀ O N (embS (x := x) (stOf c (monOf P c h)) c n) s).map
          (fun r => (r.1.tapes.output, r.2)) =
        (ProbOracleComp.runWith (histO O) (M.runOracleConfigFrom n c) (s, h)).bind
          (fun r => finLaw P O (P.ouRun r.1.tapes.output, P.hsRun r.2.2)
            (r.1.channels P.ch).queryBuffer r.2.1) := by
  intro n
  induction n with
  | zero =>
    intro c h s _ N hN
    cases hc : c.tapes.state with
    | none => exact law_sim_halted P O La hLa c hc h s 0 N (by omega)
    | some q =>
      rw [law_zero, PMF.pure_bind]
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hst : stOf (T := T) c (monOf P c h) = sSim w₀ q c.tapes.inputPos (monOf P c h) := by
        simp [stOf, hc]
      rw [hst]
      unfold lawB
      rw [SigabaNeo.law_succ_det _ _ N' _ s rfl
        (action := mkA (noW kA) none (some (finOf w₀ (monOf P c h)))) (symbol := noSy)
        (move := noMv) (fun bit => by
          change simTr P M T w₀ q c.tapes.inputPos (monOf P c h) _ _ bit = _
          rw [simTr, if_pos (by rw [symbols_ck]; simp [Compose.clkW])])]
      rw [embS_eq_fcfg, fcfg_step0, Option.toList_none, List.append_nil]
      exact law_fin O La hLa _ _ _ s N' (by omega)
  | succ n ih =>
    intro c h s hn N hN
    cases hc : c.tapes.state with
    | none => exact law_sim_halted P O La hLa c hc h s (n + 1) N (by omega)
    | some q =>
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hst : stOf (T := T) c (monOf P c h) = sSim w₀ q c.tapes.inputPos (monOf P c h) := by
        simp [stOf, hc]
      rw [hst]
      unfold lawB
      rw [SigabaNeo.law_succ_live _ _ N' _ s rfl, SigabaNeo.law_succ_live _ _ n _ (s, h) hc,
        PMF.map_bind, PMF.bind_bind]
      refine congrArg _ (funext fun bit => ?_)
      rw [tr_sim P _ c q _ n hn]
      cases hact : M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step a sy mv =>
        simp only [SigabaNeo.stepLaw]
        rw [embS_step, stOf_step c _ a sy mv, monOf_step c h a sy mv]
        exact ih (c.step a sy mv) h s (by omega) N' (by omega)
      | query o nx =>
        simp only [SigabaNeo.stepLaw, histO, PMF.bind_map, PMF.map_bind]
        have hbuf : ((embS (x := x) (T := T) (sSim w₀ q c.tapes.inputPos (monOf P c h)) c (n + 1)).channels
            o).queryBuffer = (c.channels o).queryBuffer := rfl
        rw [hbuf, PMF.bind_bind]
        refine congrArg _ (funext fun r => ?_)
        simp only [Function.comp_apply]
        obtain ⟨N'', rfl⟩ : ∃ N'', N' = N'' + 1 := ⟨N' - 1, by omega⟩
        rw [embS_receive _ c (n + 1) o _ nx r.1]
        have hrec : (⟨⟨some (sTick w₀ nx c.tapes.inputPos (P.monQuery (monOf P c h) o)), ip1 x,
            simF T (c.receive o nx r.1), simP (c.receive o nx r.1) (n + 1), []⟩,
            (c.receive o nx r.1).channels⟩ :
              Config (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) x) =
            embS (sTick w₀ nx c.tapes.inputPos (P.monQuery (monOf P c h) o))
              (c.receive o nx r.1) (n + 1) := rfl
        rw [hrec, SigabaNeo.law_succ_det _ _ N'' _ r.2 rfl
          (action := mkA (tickW kA) none (some (sSim w₀ nx c.tapes.inputPos
            (P.monQuery (monOf P c h) o)))) (symbol := noSy) (move := noMv) (fun bit => rfl),
          embS_tick]
        have hst' : sSim w₀ nx c.tapes.inputPos (P.monQuery (monOf P c h) o) =
            stOf (T := T) (c.receive o nx r.1)
              (monOf P (c.receive o nx r.1) (h ++ [(o, (c.channels o).queryBuffer)])) := by
          rw [← monOf_receive c h o nx r.1]
          simp [stOf, Config.receive]
        rw [hst']
        exact ih (c.receive o nx r.1) _ r.2 (by omega) N'' (by omega)

end SimLaw


/-! ### The clock preparation -/

section Prep

variable {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  (M : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (w₀ : List Bool)
  {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

/-- The state of the relay machine for a state of the preparation (its halt: the start of the
simulation). -/
def liftS (d : Option (Compose.DigitPrep.DState kA T)) : Option (BS P kA SA T w₀) :=
  some (match d with
    | some d => .inl d
    | none => sSim w₀ M.initial (ip1 w₀) P.mon0)

/-- A configuration of the preparation as one of the relay machine. -/
def liftC (d : Config (kA + 3) Bool (Compose.DigitPrep.DState kA T) (Fin 0) x) :
    Config (kA + 3) Bool (BS P kA SA T w₀) (Fin ops) x :=
  ⟨d.tapes.mapState (liftS P M T w₀), fun _ => {}⟩

theorem liftC_step (d : Config (kA + 3) Bool (Compose.DigitPrep.DState kA T) (Fin 0) x)
    (a : Turing.Action (kA + 3) Bool (Compose.DigitPrep.DState kA T)) :
    (liftC P M T w₀ d).step (liftAct P M T w₀ a) noSy noMv =
      liftC P M T w₀ (d.step a Fin.elim0 Fin.elim0) := by
  refine Config.ext ?_ (by funext o; simp [liftC, Config.step, noSy, noMv])
  refine Cfg.ext ?_ rfl rfl rfl rfl
  simp only [liftC, Config.step, Turing.Action.apply, liftAct, Cfg.mapState, liftS]

/-- **The preparation, in the relay machine**: along an exact run of the preparation, the relay
machine runs the lifted configurations. -/
theorem law_prep : ∀ t (d : Config (kA + 3) Bool (Compose.DigitPrep.DState kA T) (Fin 0) x)
    (s : σ), Compose.Exact (Compose.DigitPrep.dprepTM kA T) d t →
    lawB P M T w₀ O t (liftC P M T w₀ d) s =
      (Compose.law (Compose.DigitPrep.dprepTM kA T) t d).map (fun d' => (liftC P M T w₀ d', s)) := by
  intro t
  induction t with
  | zero =>
    intro d s _
    unfold lawB
    rw [SigabaNeo.law_zero, Compose.law_zero, PMF.pure_map]
  | succ t ih =>
    intro d s hex
    have hlive : d.tapes.state ≠ none := hex.1 0 (by omega) d (by simp)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
    have h1 : Compose.law (Compose.DigitPrep.dprepTM kA T) 1 d =
        PMF.pure (d.step (Compose.DigitPrep.dAct kA T q d.tapes.workTapeSymbols) Fin.elim0
          Fin.elim0) :=
      Compose.law_one_det _ _ hq _ _ _ (fun _ => rfl)
    have hl : ∀ i, Compose.law (Compose.DigitPrep.dprepTM kA T) (i + 1) d =
        Compose.law (Compose.DigitPrep.dprepTM kA T) i
          (d.step (Compose.DigitPrep.dAct kA T q d.tapes.workTapeSymbols) Fin.elim0 Fin.elim0) :=
      fun i => by rw [show i + 1 = 1 + i by omega, Compose.law_add, h1, PMF.pure_bind]
    have hex' : Compose.Exact (Compose.DigitPrep.dprepTM kA T)
        (d.step (Compose.DigitPrep.dAct kA T q d.tapes.workTapeSymbols) Fin.elim0 Fin.elim0) t :=
      ⟨fun i hi r hr => hex.1 (i + 1) (by omega) r (by rw [hl]; exact hr),
        fun r hr => hex.2 r (by rw [hl]; exact hr)⟩
    unfold lawB
    have hq' : (liftC P M T w₀ d).tapes.state = some (.inl q) := by
      simp [liftC, Cfg.mapState, liftS, hq]
    rw [SigabaNeo.law_succ_det _ _ t _ s hq'
      (action := liftAct P M T w₀ (Compose.DigitPrep.dAct kA T q d.tapes.workTapeSymbols))
      (symbol := noSy) (move := noMv) (fun bit => rfl), liftC_step, hl]
    exact ih _ s hex'

end Prep

/-! ### The relay machine and its law -/

/-- The clock of the relay machine for `kA` work tapes and the clock `T`, for answers of at most
`La` bits. -/
noncomputable def relayTime (kA T La : ℕ) : ℕ :=
  Compose.DigitPrep.dprepTime kA T + (2 * T + 1 + finTime P La)

section Main

variable {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  (M : MultiTapePTM kA Bool SA (Fin ops)) (T : ℕ) (w₀ : List Bool)
  {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool))


theorem liftC_initial (x : List Bool) :
    liftC P M T w₀ ((Compose.DigitPrep.dprepTM kA T).initialConfig x) =
      (relayPTM P M T w₀).initialConfig x := rfl

theorem liftC_dFin (x : List Bool) :
    liftC P M T w₀ (Compose.DigitPrep.dFin (x := x) kA T T) =
      embS (x := x) (stOf (T := T) (M.initialConfig w₀) (monOf P (M.initialConfig w₀) []))
        (M.initialConfig w₀) T := by
  refine Config.ext ?_ (by funext o; rfl)
  refine Cfg.ext ?_ ?_ ?_ ?_ rfl
  · simp only [liftC, Cfg.mapState, liftS, Compose.DigitPrep.dFin, Compose.DigitPrep.gc, embS,
      stOf, MultiTapeMachine.initialConfig, Cfg.init]
    rfl
  · rfl
  · funext j
    simp only [liftC, Cfg.mapState, Compose.DigitPrep.dFin, Compose.DigitPrep.gc,
      Compose.DigitPrep.dF, embS, simF, MultiTapeMachine.initialConfig, Cfg.init, List.map_nil]
    by_cases h : j.val < kA
    · simp [h, show j.val < kA + 1 by omega, SigabaNeo.AndThen.tapeOfList_nil]
    · by_cases h1 : j.val = kA + 1
      · simp [h, h1]
      · by_cases h2 : j.val = kA
        · simp [h, h1, h2, SigabaNeo.AndThen.tapeOfList_nil]
        · simp [h, h1, h2, show ¬ j.val < kA + 1 by omega]
  · funext j
    simp only [liftC, Cfg.mapState, Compose.DigitPrep.dFin, Compose.DigitPrep.gc,
      Compose.DigitPrep.dP, embS, simP, MultiTapeMachine.initialConfig, Cfg.init]
    by_cases h : j.val < kA
    · simp [h, show j.val < kA + 1 by omega]
    · by_cases h1 : j.val = kA + 1
      · simp [h, h1]
      · by_cases h2 : j.val = kA
        · simp [h, h1, h2]
        · simp [h, h1, h2, show ¬ j.val < kA + 1 by omega]

/-- **The law of the relay machine**: for an oracle `O` whose answers have at most `La` bits, the
output and the oracle state of the relay machine on any input are those of `M` run for `T` steps
on `w₀` against the history oracle of `O`, followed by the finisher (the flush of the leftover
buffer of `ch`, the query `qWord μ`, the output of the answer automaton), where `μ` is the output
automaton on `M`'s output and the history automaton on its queries. -/
theorem law_relay (La : ℕ) (hLa : ∀ q s, ∀ r ∈ (O q s).support, r.1.length ≤ La)
    (x : List Bool) (s : σ) :
    ProbOracleComp.runWith O ((relayPTM P M T w₀).runOracle (relayTime P kA T La) x) s =
      (ProbOracleComp.runWith (histO O) (M.runOracleConfigFrom T (M.initialConfig w₀)) (s, [])).bind
        (fun r => finLaw P O (P.ouRun r.1.tapes.output, P.hsRun r.2.2)
          (r.1.channels P.ch).queryBuffer r.2.1) := by
  rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, relayTime,
    SigabaNeo.law_add, ← liftC_initial]
  have hrun := Compose.DigitPrep.runs_dprep kA T x
  have e := law_prep P M T w₀ O _ _ s hrun.1
  unfold lawB at e
  rw [e, hrun.2, PMF.pure_map, PMF.pure_bind, liftC_dFin]
  have := law_sim (M := M) (x := x) P O La hLa T (M.initialConfig w₀) [] s le_rfl _ le_rfl
  unfold lawB at this
  rw [← this]
  rfl

end Main


/-! ### The relay machine of an adversary, and its cost -/

section Cost

variable {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool))

/-- **The relay machine** of the adversary `A : Machine ops` for the relay specification `P`, the
virtual input `w₀` and answers of at most `La` bits: a `Machine ops` with the same channels. -/
noncomputable def relay (A : Machine ops) (w₀ : List Bool) (La : ℕ) : Machine ops :=
  Machine.ofPTMOps (relayPTM P A.machine A.time w₀) (relayTime P A.tapes A.time La)

/-- **The law of the relay machine** (`law_relay`): against an oracle whose answers have at most
`La` bits, its output and final oracle state are those of `A` run on `w₀` against the history
oracle (with the configuration it ends in), followed by the finisher. -/
theorem runWith_relay (A : Machine ops) (w₀ : List Bool) (La : ℕ)
    (hLa : ∀ q s, ∀ r ∈ (O q s).support, r.1.length ≤ La) (x : List Bool) (s : σ) :
    (relay P A w₀ La).runWith O x s =
      (ProbOracleComp.runWith (histO O) (A.machine.runOracleConfigFrom A.time
          (A.machine.initialConfig w₀)) (s, [])).bind
        (fun r => finLaw P O (P.ouRun r.1.tapes.output, P.hsRun r.2.2)
          (r.1.channels P.ch).queryBuffer r.2.1) := by
  rw [relay, Machine.runWith_ofPTMOps]
  exact law_relay P A.machine A.time w₀ O La hLa x s

/-- The states per state of the adversary: virtual input heads, monitors, the tick flag. -/
def kSim (wl : ℕ) : ℕ := (wl + 2) * Fintype.card P.Mon * 2

/-- The states of the finisher. -/
noncomputable def kFin : ℕ := Fintype.card (FinS P)

theorem states_relay (A : Machine ops) (w₀ : List Bool) (La : ℕ) :
    (relay P A w₀ La).states =
      ((Inline.clockDigits A.tapes A.time).length + 6) + A.states * kSim P w₀.length + kFin P := by
  simp only [relay, Machine.states_ofPTMOps, BS, SimS, Fintype.card_sum, Fintype.card_prod,
    Compose.DigitPrep.card_DState, Fintype.card_fin, Fintype.card_bool, kSim, kFin,
    Inline.LStep.card]
  ring

theorem tapes_relay (A : Machine ops) (w₀ : List Bool) (La : ℕ) :
    (relay P A w₀ La).tapes = A.tapes + 3 := rfl

theorem time_relay_le (A : Machine ops) (w₀ : List Bool) (La : ℕ) :
    (relay P A w₀ La).time ≤ 10 * A.time + 7 + finTime P La := by
  have h1 := Compose.DigitPrep.dprepTime_le A.tapes A.time
  have h2 := SigabaNeo.clockDigits_length_le_size A.tapes A.time
  have h3 := SigabaNeo.size_le_self' A.time
  simp only [relay, Machine.time_ofPTMOps, relayTime]
  omega

/-- The constant of the description length. -/
noncomputable def kDesc (wl : ℕ) : ℕ :=
  9720 * (kSim P wl + kFin P + 6) * 3 ^ ops *
    (21 + 4 * ops + Nat.size ops + Nat.size (kSim P wl + kFin P + 6))

theorem descLen_relay_le (A : Machine ops) (w₀ : List Bool) (La : ℕ) :
    (relay P A w₀ La).descLen ≤ kDesc P w₀.length * A.cost := by
  have hcore := SigabaNeo.digit_core_aux A.tapes A.states A.time
    (Inline.clockDigits A.tapes A.time).length A.cost A.one_le_states' (by unfold Machine.cost; omega)
    (A.descLen_ge.trans (by unfold Machine.cost; omega))
    (SigabaNeo.clockDigits_length_le_size _ _) (SigabaNeo.clockDigits_mul_le _ _)
    (SigabaNeo.clockDigits_length_digits _ _)
  have hs := A.one_le_states'
  rw [Machine.descLen, states_relay, tapes_relay]
  unfold kDesc
  generalize (Inline.clockDigits A.tapes A.time).length = h at *
  generalize A.cost = X at *
  generalize A.states = s at *
  generalize A.tapes = k at *
  generalize kSim P w₀.length = a
  generalize kFin P = b
  set K := a + b + 6 with hK
  set C := 21 + 4 * ops + Nat.size ops + Nat.size K with hC
  set u := k + 1 + Nat.size s + h with hu
  set S := h + 6 + s * a + b with hSdef
  have hS : S ≤ (s + h) * K := by
    rw [hSdef, hK]; nlinarith
  have hsize : Nat.size S ≤ Nat.size s + h + 1 + Nat.size K := by
    have e1 := Nat.size_le_size hS
    have e2 := SigabaNeo.size_mul_le' (s + h) K
    have e3 := SigabaNeo.size_add_le' s h
    have e4 := SigabaNeo.size_le_self' h
    omega
  have hE : Machine.entryBits (k + 3) S ops ≤ C * u := by
    unfold Machine.entryBits
    have hu1 : 1 ≤ u := by omega
    have : C * u = C + C * (u - 1) := by
      obtain ⟨v, hv⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
      rw [hv, Nat.add_sub_cancel]; ring
    have h21 : 21 * (u - 1) ≤ C * (u - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  calc 6 * S * 3 ^ (k + 3) * 3 ^ ops * Machine.entryBits (k + 3) S ops
      ≤ 6 * ((s + h) * K) * 3 ^ (k + 3) * 3 ^ ops * (C * u) := by gcongr
    _ = 162 * K * 3 ^ ops * C * (3 ^ k * (s + h) * u) := by rw [pow_add]; ring
    _ ≤ 162 * K * 3 ^ ops * C * (60 * X) := by gcongr
    _ = 9720 * K * 3 ^ ops * C * X := by ring

/-- The cost factor of the relay machine. -/
noncomputable def relayFactor (wl La : ℕ) : ℕ := 17 + finTime P La + kDesc P wl

/-- **The cost of the relay machine** is linear in that of the adversary, with a factor that
depends only on the specification, the length of `w₀` and the answer bound `La`. -/
theorem cost_relay_le (A : Machine ops) (w₀ : List Bool) (La : ℕ) :
    (relay P A w₀ La).cost ≤ relayFactor P w₀.length La * A.cost := by
  have ht := time_relay_le P A w₀ La
  have hd := descLen_relay_le P A w₀ La
  have h1 := A.one_le_cost
  have hT : A.time ≤ A.cost := by unfold Machine.cost; omega
  have e : relayFactor P w₀.length La * A.cost =
      17 * A.cost + finTime P La * A.cost + kDesc P w₀.length * A.cost := by
    unfold relayFactor; ring
  have e2 : finTime P La ≤ finTime P La * A.cost := Nat.le_mul_of_pos_right _ (by omega)
  rw [Machine.cost, e]
  omega

end Cost


/-! ### Tools for applications -/

section Tools

/-- **Oracles related by a map of states.** If `O₂` from `f s` is `O₁` from `s` with the state
mapped by `f`, runs against `O₂` from `f s` are runs against `O₁` from `s`, the state mapped. -/
theorem runWith_stateMap {Q σ₁ σ₂ α : Type} (O₁ : Q → StateT σ₁ PMF (List Bool))
    (O₂ : Q → StateT σ₂ PMF (List Bool)) (f : σ₁ → σ₂)
    (h : ∀ q s, O₂ q (f s) = (O₁ q s).map fun r => (r.1, f r.2))
    (Pr : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s, ProbOracleComp.runWith O₂ Pr (f s) =
      (ProbOracleComp.runWith O₁ Pr s).map fun r => (r.1, f r.2) := by
  induction Pr using ProbOracleComp.induction with
  | pure a => intro s; simp
  | sample_bind n cont ih =>
    intro s
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun i => ih i s)
  | query_bind q cont ih =>
    intro s
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rw [h, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

variable {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool))

/-- **The law of the relay machine when the flush does not matter**: if the finisher's law does
not depend on the leftover buffer, the relay machine's output and oracle state are those of
`A.runWith` against the history oracle, followed by the finisher. -/
theorem runWith_relay_of_flush (A : Machine ops) (w₀ : List Bool) (La : ℕ)
    (hLa : ∀ q s, ∀ r ∈ (O q s).support, r.1.length ≤ La)
    (F : P.Ou × P.Hs → σ → PMF (List Bool × σ)) (hF : ∀ μf b s, finLaw P O μf b s = F μf s)
    (x : List Bool) (s : σ) :
    (relay P A w₀ La).runWith O x s =
      (A.runWith (histO O) w₀ (s, [])).bind
        (fun r => F (P.ouRun r.1, P.hsRun r.2.2) r.2.1) := by
  rw [runWith_relay P O A w₀ La hLa x s, Machine.runWith, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, PMF.bind_map]
  exact congrArg _ (funext fun r => hF _ _ _)

/-- A finisher law against an oracle with a trivial state does not depend on the flush. -/
theorem finLaw_unit (O : Fin ops × List Bool → StateT Unit PMF (List Bool)) (μf : P.Ou × P.Hs)
    (b : List Bool) (s : Unit) :
    finLaw P O μf b s = (O (P.ch, P.qWord μf) ()).map fun r2 =>
      (P.oWord (P.anRun (P.anInit μf) r2.1), r2.2) := by
  unfold finLaw
  have e : (fun r1 : List Bool × Unit => (O (P.ch, P.qWord μf) r1.2).map fun r2 =>
      (P.oWord (P.anRun (P.anInit μf) r2.1), r2.2)) = fun _ => (O (P.ch, P.qWord μf) ()).map
        fun r2 => (P.oWord (P.anRun (P.anInit μf) r2.1), r2.2) := rfl
  rw [e]
  exact PMF.bind_const _ _

end Tools

/-! ### Bounded words, a reusable automaton state -/

/-- Words of at most `n` bits. -/
abbrev WordLe (n : ℕ) : Type := {w : List Bool // w.length ≤ n}

/-- The words of at most `n` bits are finitely many (they inject into lengths and bit vectors). -/
noncomputable instance (n : ℕ) : Fintype (WordLe n) :=
  Fintype.ofInjective (fun w : WordLe n => ((⟨w.1.length, by have := w.2; omega⟩ : Fin (n + 1)),
      fun i : Fin n => w.1.getD i.val false)) (by
    intro u v h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨hl, hb⟩ := h
    refine Subtype.ext (List.ext_getElem hl fun i h1 h2 => ?_)
    have := congrFun hb ⟨i, lt_of_lt_of_le h1 u.2⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using this)

/-- **The recorder of the first `n` bits**: it keeps the word read so far while it has at most `n`
bits, and `none` after. -/
def recStep (n : ℕ) : Option (WordLe n) → Bool → Option (WordLe n)
  | some w, b => if h : w.1.length < n then some ⟨w.1 ++ [b], by simp; omega⟩ else none
  | none, _ => none

/-- The recorder after a word. -/
theorem recRun (n : ℕ) (w : List Bool) :
    w.foldl (recStep n) (some ⟨[], by simp⟩) =
      if h : w.length ≤ n then some ⟨w, h⟩ else none := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    by_cases h : w.length ≤ n
    · rw [dif_pos h]
      simp only [recStep]
      by_cases h' : w.length < n
      · rw [dif_pos h', dif_pos (by omega)]
      · rw [dif_neg h', dif_neg (by omega)]
    · rw [dif_neg h, dif_neg (by omega)]
      rfl


/-! ### Forwarding handlers: the interface of the open generalization -/

/-- **A forwarding handler routine**: a fair-coin machine with `k` work tapes and the host's
`ops'` channels (it may query them), finitely many states and a worst-case clock. It runs on the
empty input. -/
structure FwdRoutine (k ops' : ℕ) where
  /-- The control states. -/
  State : Type
  [fintype : Fintype State]
  [decEq : DecidableEq State]
  /-- The machine. -/
  machine : MultiTapePTM k Bool State (Fin ops')
  /-- The worst-case number of steps. -/
  time : ℕ

attribute [instance] FwdRoutine.fintype FwdRoutine.decEq

/-- The start of a forwarding routine on the words `ws` (heads at the start), the host's channels
in the state `chs`. -/
def FwdRoutine.startCfg {k ops' : ℕ} (H : FwdRoutine k ops') (ws : Fin k → List Bool)
    (chs : Fin ops' → Channel Bool) : Config k Bool H.State (Fin ops') [] :=
  ⟨wordsCfg [] (some H.machine.initial) ws [], chs⟩

/-- **Specification of a forwarding routine** against the host's oracle `O'`: from the words
`ws₀`, whatever the state of the host's channels (with empty query buffers), on every coin
sequence and every answer of `O'` it halts within `time` steps with every head at the start and
empty query buffers, and the joint law of its final tapes and of the host oracle's state, from
the oracle state `t`, is that of the words and state drawn from `μ t`. -/
def FwdRuns {k ops' : ℕ} {τ : Type} (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))
    (H : FwdRoutine k ops') (ws₀ : Fin k → List Bool) (μ : τ → PMF ((Fin k → List Bool) × τ)) :
    Prop :=
  ∀ chs : Fin ops' → Channel Bool, (∀ o, (chs o).queryBuffer = []) → ∀ t : τ,
    (∀ f ∈ (ProbOracleComp.runWith O' (H.machine.runOracleConfigFrom H.time (H.startCfg ws₀ chs))
        t).support,
      f.1.tapes.state = none ∧ (∀ i, f.1.tapes.workTapePos i = 0) ∧
        ∀ o, (f.1.channels o).queryBuffer = []) ∧
    (ProbOracleComp.runWith O' (H.machine.runOracleConfigFrom H.time (H.startCfg ws₀ chs)) t).map
        (fun f => (f.1.tapes.workTapes, f.2)) =
      (μ t).map (fun r => (fun i => tapeOfList (r.1 i), r.2))

end Foundations.Relay
