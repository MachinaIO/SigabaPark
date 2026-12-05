import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy.Redirect
import SigabaNeoStd.Machines.Inline.PerQuery

/-!
# Running an arbitrary closed machine as a clean phase

For a closed machine `M : Machine` (known only through its run law `M.run` and its clock
`M.time`), `tidyP M` is a fair-coin machine with `2 · M.tapes` work tapes that runs `M` on its own
input for exactly `M.time` steps and then leaves every work tape blank with its head on the start
cell and the input head rewound: in cslib-frontier's terms it **computes `M.run` tidily**
(`computesTidily_tidyP`), within the clock
`tidyTime M = (M.time + 2) + (M.tapes · (5 · M.time + 5) + 1) + (M.time + 2)`.

## The construction (`tidyP M = csPTM M ⨟ (clearList ⨟ rewindInput)`)

1. `csPTM M` (the *clocked shadow*): work tape `k + i` shadows `M`'s work tape `i` (cslib-frontier's
   `shadow`, with the marks `false` on the start cell and `true` elsewhere), and the control keeps
   a step counter `n ≤ M.time`. A first step marks the start cells; then each step performs `M`'s
   instruction (for the same coin) and marks the cells under the shadow heads; after `M.time`
   steps, or when `M` halts, the machine halts.
2. cslib-frontier's deterministic `clearList` clears every work tape along its shadow
   (`exists_runPath_clearList`), and `rewindInput` rewinds the input head.

The shadow is needed because `M` may leave blanks among the cells it wrote.

## Main results

* `law_cs`: the law of the clocked shadow: its outputs are those of `M` after `M.time` steps, and
  every final configuration is ready to be cleared (`Ready`).
* `runFrom_cleanD`: the clearing phase on a ready configuration.
* **`computesTidily_tidyP`**: `(tidyP M).ComputesTidily x (tidyTime M) (sampleRun M x)` for every
  input `x`, where `sampleRun M x` samples `M.run x`.
* The number of control states, `1 + M.states (M.time + 1) + 4 M.tapes + 3`, is computed in
  `Def_Foundations_MachineRoutine` (`natCard_tidyState`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.TidyRun

open SigabaNeo Cslib Turing MultiTapeMachine MultiTapeTM

variable (M : Machine)

/-! ### The clocked shadow -/

/-- The states of the clocked shadow: `none` (mark the start cells), or `M`'s state and the number
of steps made. -/
abbrev CS : Type := Option (Fin M.states × Fin (M.time + 1))

/-- The shadow part of a simulated instruction: mark the cell under each shadow head (with `true`
unless it is marked), and move with `M`'s head. -/
def shadowW (a : Turing.Action M.tapes Bool (Fin M.states)) (w : Fin (M.tapes + M.tapes) → Option Bool) :
    Fin M.tapes → Option (Option Bool) × SignType :=
  fun i => (if (w (Fin.natAdd M.tapes i)).isNone then some (some true) else none, (a.workTapes i).2)

/-- The simulated instruction: `M`'s instruction `a` with the counter `n + 1`. -/
def simAct (a : Turing.Action M.tapes Bool (Fin M.states)) (w : Fin (M.tapes + M.tapes) → Option Bool)
    (n' : Fin (M.time + 1)) : Turing.Action (M.tapes + M.tapes) Bool (CS M) :=
  ⟨a.inputTape, Fin.append a.workTapes (shadowW M a w), a.output, a.state.map fun q => some (q, n')⟩

/-- The marking instruction. -/
def markAct : Turing.Action (M.tapes + M.tapes) Bool (CS M) :=
  ⟨0, Fin.append (fun _ => (none, 0)) (fun _ => (some (some false), 0)), none,
    some (some (M.machine.initial, 0))⟩

/-- The halting instruction. -/
def haltAct : Turing.Action (M.tapes + M.tapes) Bool (CS M) := ⟨0, fun _ => (none, 0), none, none⟩

/-- The transitions of the clocked shadow. -/
def csTr (q : CS M) (inp : Option Bool) (w : Fin (M.tapes + M.tapes) → Option Bool)
    (_ : Empty → Option Bool) (bit : Bool) :
    MultiTapeMachine.Action (M.tapes + M.tapes) Bool (CS M) Empty :=
  match q with
  | none => .step (markAct M) (fun e => e.elim) (fun e => e.elim)
  | some (q, n) =>
    if h : n.val < M.time then
      match M.machine.tr q inp (fun i => w (Fin.castAdd M.tapes i)) Fin.elim0 bit with
      | .step a _ _ => .step (simAct M a w ⟨n.val + 1, by omega⟩) (fun e => e.elim) (fun e => e.elim)
      | .query o _ => o.elim0
    else .step (haltAct M) (fun e => e.elim) (fun e => e.elim)

/-- **The clocked shadow** of `M`. -/
def csPTM : MultiTapePTM (M.tapes + M.tapes) Bool (CS M) where
  initial := none
  tr := csTr M

/-! ### The clearing phase -/

/-- Clear every work tape along its shadow, then rewind the input head. -/
noncomputable def cleanD : MultiTapeTM (M.tapes + M.tapes) Bool
    (ClearListState (List.finRange M.tapes).length ⊕ RewindState) :=
  (clearList false true (List.finRange M.tapes)).seq
    ((rewindInput Bool).extendTapes (noTapes (M.tapes + M.tapes)))

/-- **The tidy run of `M`.** -/
noncomputable def tidyP : MultiTapePTM (M.tapes + M.tapes) Bool
    (CS M ⊕ (ClearListState (List.finRange M.tapes).length ⊕ RewindState)) :=
  (csPTM M).seq (MultiTapePTM.ofDeterministic (cleanD M))

/-- The clock of the clearing phase. -/
def cleanTime : ℕ := (M.tapes * (5 * M.time + 5) + 1) + (M.time + 2)

/-- **The clock of the tidy run.** -/
def tidyTime : ℕ := (M.time + 2) + cleanTime M

/-! ### Configurations of the simulation -/

section Sim

variable {x : List Bool}

/-- The configuration of the clocked shadow mirroring the configuration `c` of `M` after `n`
steps, with the shadows marking the cells `V`. -/
def liftT (n : Fin (M.time + 1)) (c : Cfg M.tapes Bool (Fin M.states) x)
    (V : Fin M.tapes → Finset ℤ) : Cfg (M.tapes + M.tapes) Bool (CS M) x :=
  ⟨c.state.map fun q => some (q, n), c.inputPos,
    Fin.append c.workTapes fun i => shadowTape false true (V i),
    Fin.append c.workTapePos c.workTapePos, c.output⟩

/-- The same, as a configuration with (no) channels. -/
def liftC (n : Fin (M.time + 1)) (c : Config M.tapes Bool (Fin M.states) (Fin 0) x)
    (V : Fin M.tapes → Finset ℤ) : Config (M.tapes + M.tapes) Bool (CS M) Empty x :=
  ⟨liftT M n c.tapes V, fun e => e.elim⟩

theorem symbols_liftT (n : Fin (M.time + 1)) (c : Cfg M.tapes Bool (Fin M.states) x)
    (V : Fin M.tapes → Finset ℤ) :
    (liftT M n c V).workTapeSymbols = Fin.append c.workTapeSymbols
      fun i => shadowTape false true (V i) (c.workTapePos i) := by
  funext l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;>
    simp only [liftT, Cfg.workTapeSymbols, Fin.append_left, Fin.append_right]

theorem inputSymbol_liftT (n : Fin (M.time + 1)) (c : Cfg M.tapes Bool (Fin M.states) x)
    (V : Fin M.tapes → Finset ℤ) : (liftT M n c V).inputSymbol = c.inputSymbol := rfl

/-- A simulated step. -/
theorem apply_simAct (n : Fin (M.time + 1)) (n' : Fin (M.time + 1))
    (c : Cfg M.tapes Bool (Fin M.states) x) (V : Fin M.tapes → Finset ℤ)
    (a : Turing.Action M.tapes Bool (Fin M.states)) :
    (simAct M a (liftT M n c V).workTapeSymbols n').apply (liftT M n c V) =
      liftT M n' (a.apply c) fun i => insert (c.workTapePos i) (V i) := by
  rw [symbols_liftT]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [Turing.Action.apply, simAct, liftT, Fin.append_left]
    · simp only [Turing.Action.apply, simAct, liftT, Fin.append_right, shadowW, shadowTape_insert]
      split_ifs <;> rfl
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;>
      simp only [Turing.Action.apply, simAct, liftT, Fin.append_left, Fin.append_right, shadowW]

end Sim


/-! ### The invariant of the simulation -/

section Inv

variable {x : List Bool}

/-- **The invariant after `n` steps**: on each work tape the marked cells and the cell under the
head form an interval `[-a, b]` with `a, b ≤ n`, outside of which the tape is blank; the input head
is at most `n + 1`. -/
structure Inv (n : ℕ) (c : Cfg M.tapes Bool (Fin M.states) x) (V : Fin M.tapes → Finset ℤ) :
    Prop where
  tape : ∀ i, ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧
    insert (c.workTapePos i) (V i) = Finset.Icc (-(a : ℤ)) b ∧
    ∀ y ∉ Finset.Icc (-(a : ℤ)) b, c.workTapes i y = none
  input : c.inputPos.val ≤ n + 1

theorem inv_init (c : Cfg M.tapes Bool (Fin M.states) x) (hpos : ∀ i, c.workTapePos i = 0)
    (hblank : ∀ i y, c.workTapes i y = none) (hin : c.inputPos.val = 1) :
    Inv M 0 c fun _ => ∅ := by
  refine ⟨fun i => ⟨0, 0, le_rfl, le_rfl, ?_, fun y _ => hblank i y⟩, by omega⟩
  rw [hpos i]
  ext y
  simp

theorem moveInputPos_le {n : ℕ} (p : Fin (n + 2)) (d : SignType) :
    (moveInputPos p d).val ≤ p.val + 1 := by
  unfold moveInputPos
  dsimp only
  split_ifs with h
  · simp only
    rcases d with _ | _ | _ <;> simp [SignType.cast] <;> omega
  · simp only
    have := p.isLt
    rcases d with _ | _ | _ <;> simp [SignType.cast] at h ⊢ <;> omega

/-- **The invariant is preserved** by every instruction. -/
theorem inv_apply {n : ℕ} {c : Cfg M.tapes Bool (Fin M.states) x} {V : Fin M.tapes → Finset ℤ}
    (h : Inv M n c V) (a : Turing.Action M.tapes Bool (Fin M.states)) :
    Inv M (n + 1) (a.apply c) fun i => insert (c.workTapePos i) (V i) := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨al, bl, ha, hb, hI, hB⟩ := h.tape i
    have hp : c.workTapePos i ∈ Finset.Icc (-(al : ℤ)) bl := hI ▸ Finset.mem_insert_self _ _
    rw [Finset.mem_Icc] at hp
    set d := (a.workTapes i).2
    have hd : (d : ℤ) = -1 ∨ (d : ℤ) = 0 ∨ (d : ℤ) = 1 := by
      rcases d with _ | _ | _ <;> simp [SignType.cast]
    set p' := c.workTapePos i + d
    refine ⟨if p' < -(al : ℤ) then al + 1 else al, if (bl : ℤ) < p' then bl + 1 else bl, ?_, ?_,
      ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · show insert p' (insert (c.workTapePos i) (V i)) = _
      rw [hI]
      ext y
      simp only [Finset.mem_insert, Finset.mem_Icc]
      split_ifs with h1 h2 h2 <;> push_cast <;> omega
    · intro y hy
      have hy' : y ∉ Finset.Icc (-(al : ℤ)) bl := by
        intro hm
        apply hy
        rw [Finset.mem_Icc] at hm ⊢
        split_ifs <;> push_cast <;> omega
      have hne : y ≠ c.workTapePos i := by
        rintro rfl
        exact hy' (Finset.mem_Icc.mpr hp)
      rcases hw : (a.workTapes i).1 with _ | sy
      · simp only [Turing.Action.apply_workTapes, hw]
        exact hB y hy'
      · simp only [Turing.Action.apply_workTapes, hw]
        rw [Function.update_of_ne hne]
        exact hB y hy'
  · have := h.input
    have := moveInputPos_le c.inputPos a.inputTape
    simp only [Turing.Action.apply_inputPos]
    omega

theorem inv_mono {n n' : ℕ} {c : Cfg M.tapes Bool (Fin M.states) x} {V : Fin M.tapes → Finset ℤ}
    (h : Inv M n c V) (hn : n ≤ n') : Inv M n' c V := by
  refine ⟨fun i => ?_, by have := h.input; omega⟩
  obtain ⟨a, b, ha, hb, hI, hB⟩ := h.tape i
  exact ⟨a, b, by omega, by omega, hI, hB⟩

/-- **A configuration ready to be cleared**: every work tape with its shadow is `PairReady`, with
`a, b ≤ T`, and the input head is at most `T + 1`. -/
structure Ready (T : ℕ) {σ : Type} (C : Cfg (M.tapes + M.tapes) Bool σ x) : Prop where
  pair : ∀ i, ∃ a b c : ℕ, ∃ V : Finset ℤ, a ≤ T ∧ b ≤ T ∧ PairReady false true C i a b c V
  input : C.inputPos.val ≤ T + 1

/-- A configuration with the tapes of a lift of a configuration satisfying the invariant is
ready. -/
theorem ready_of_inv {T : ℕ} {n : Fin (M.time + 1)} {c : Cfg M.tapes Bool (Fin M.states) x}
    {V : Fin M.tapes → Finset ℤ} (h : Inv M T c V) {σ : Type}
    (C : Cfg (M.tapes + M.tapes) Bool σ x) (hin : C.inputPos = (liftT M n c V).inputPos)
    (hw : C.workTapes = (liftT M n c V).workTapes)
    (hp : C.workTapePos = (liftT M n c V).workTapePos) : Ready M T C := by
  refine ⟨fun i => ?_, by rw [hin]; exact h.input⟩
  obtain ⟨a, b, ha, hb, hI, hB⟩ := h.tape i
  have hpm : c.workTapePos i ∈ Finset.Icc (-(a : ℤ)) b := hI ▸ Finset.mem_insert_self _ _
  rw [Finset.mem_Icc] at hpm
  refine ⟨a, b, (c.workTapePos i + a).toNat, V i, ha, hb, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hp]; simp only [liftT, Fin.append_left]; omega
  · rw [hp]; simp only [liftT, Fin.append_right]; omega
  · rw [show (((c.workTapePos i + a).toNat : ℕ) : ℤ) - a = c.workTapePos i by omega]
    exact hI
  · rw [hw]; simp only [liftT, Fin.append_right]
  · intro y hy
    rw [hw]; simp only [liftT, Fin.append_left]
    exact hB y hy

end Inv

/-! ### The clearing phase on a ready configuration -/

section Clean

variable {x : List Bool}

theorem clearedCfg_all {σ σ' : Type} (C : Cfg (M.tapes + M.tapes) Bool σ x) :
    clearedCfg (σ' := σ') (List.finRange M.tapes) C =
      ⟨none, C.inputPos, fun _ _ => none, fun _ => 0, C.output⟩ := by
  simp [clearedCfg]

/-- **The clearing phase**: from a ready configuration, `cleanTime M` steps of `cleanD M` blank
every work tape, park every head on the start cell, rewind the input head and keep the output. -/
theorem runFrom_cleanD {σ : Type} (C : Cfg (M.tapes + M.tapes) Bool σ x) (h : Ready M M.time C) :
    (cleanD M).runFrom (C.withState (some (cleanD M).q₀)) (cleanTime M) =
      wordsCfg x none (fun _ => []) C.output := by
  choose a b c V ha hb hP using h.pair
  obtain ⟨pB, hhB, hlB, htB⟩ := exists_runPath_clearList (σ := σ) Bool.false_ne_true
    (List.finRange M.tapes) (List.nodup_finRange _) a b c V C (fun i _ => hP i)
  rw [clearedCfg_all] at hlB
  set tC := M.tapes * (5 * M.time + 5) + 1
  have hsum : ((List.finRange M.tapes).map fun i => a i + 2 * b i + c i + 5).sum ≤
      M.tapes * (5 * M.time + 5) := by
    have := List.sum_le_card_nsmul ((List.finRange M.tapes).map fun i => a i + 2 * b i + c i + 5)
      (5 * M.time + 5) (by
        intro y hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
        have hc : (c i : ℤ) - a i ∈ Finset.Icc (-(a i : ℤ)) (b i) :=
          (hP i).insert_eq ▸ Finset.mem_insert_self _ _
        rw [Finset.mem_Icc] at hc
        have := ha i
        have := hb i
        omega)
    simpa using this
  have hA : (clearList false true (List.finRange M.tapes)).runFrom
      (C.withState (some (clearList false true (List.finRange M.tapes)).q₀)) tC =
      ⟨none, C.inputPos, fun _ _ => none, fun _ => 0, C.output⟩ := by
    rw [← hhB, runFrom_eq_of_runPath (by rw [hlB]) (by omega), hlB]
  set mid : Cfg (M.tapes + M.tapes) Bool (ClearListState (List.finRange M.tapes).length) x :=
    ⟨none, C.inputPos, fun _ _ => none, fun _ => 0, C.output⟩
  have hR : ((rewindInput Bool).extendTapes (noTapes (M.tapes + M.tapes))).runFrom
      (mid.withState (some ((rewindInput Bool).extendTapes (noTapes (M.tapes + M.tapes))).q₀))
      (C.inputPos.val - 1 + 2) = ⟨none, 1, fun _ _ => none, fun _ => 0, C.output⟩ := by
    rw [runFrom_noTapes]
    simp only [mid, noTapesCfg, Cfg.withState, extendTapes_q₀, runFrom_rewindInput]
  have hR' : ((rewindInput Bool).extendTapes (noTapes (M.tapes + M.tapes))).runFrom
      (mid.withState (some ((rewindInput Bool).extendTapes (noTapes (M.tapes + M.tapes))).q₀))
      (M.time + 2) = ⟨none, 1, fun _ _ => none, fun _ => 0, C.output⟩ := by
    rw [runFrom_eq_of_halt _ _ (τ := C.inputPos.val - 1 + 2) (by have := h.input; omega)
      (by rw [hR]), hR]
  have := runFrom_seq (tm₀ := clearList false true (List.finRange M.tapes))
    (tm₁ := (rewindInput Bool).extendTapes (noTapes (M.tapes + M.tapes)))
    (cfg := C.withState (some (clearList false true (List.finRange M.tapes)).q₀))
    (mid := mid) hA rfl hR' rfl
  have hstart : C.withState (some (cleanD M).q₀) =
      (C.withState (some (clearList false true (List.finRange M.tapes)).q₀)).mapState
        (handOver ((rewindInput Bool).extendTapes (noTapes (M.tapes + M.tapes))).q₀) := rfl
  rw [hstart, show cleanTime M = tC + (M.time + 2) from rfl]
  unfold cleanD
  rw [this]
  refine Cfg.ext rfl rfl ?_ rfl rfl
  funext i
  exact tapeOfList_nil.symm

end Clean

/-! ### The law of the clocked shadow -/

section Law

variable {x : List Bool} {σ : Type} (O : Empty × List Bool → StateT σ PMF (List Bool))

/-- The law of the clocked shadow after `j` steps. -/
noncomputable def lawT (j : ℕ) (c : Config (M.tapes + M.tapes) Bool (CS M) Empty x) (s : σ) :
    PMF (Config (M.tapes + M.tapes) Bool (CS M) Empty x × σ) :=
  ProbOracleComp.runWith O ((csPTM M).runOracleConfigFrom j c) s

/-- The law of `M` after `j` steps. -/
noncomputable def lawM (j : ℕ) (c : Config M.tapes Bool (Fin M.states) (Fin 0) x) :
    PMF (Config M.tapes Bool (Fin M.states) (Fin 0) x × Unit) :=
  ProbOracleComp.runWith (fun e : Fin 0 × List Bool => e.1.elim0)
    (M.machine.runOracleConfigFrom j c) ()

theorem liftC_step (n n' : Fin (M.time + 1)) (c : Config M.tapes Bool (Fin M.states) (Fin 0) x)
    (V : Fin M.tapes → Finset ℤ) (a : Turing.Action M.tapes Bool (Fin M.states))
    (sy : Fin 0 → Option Bool) (mv : Fin 0 → SignType) :
    (liftC M n c V).step (simAct M a (liftT M n c.tapes V).workTapeSymbols n')
        (fun e => e.elim) (fun e => e.elim) =
      liftC M n' (c.step a sy mv) fun i => insert (c.tapes.workTapePos i) (V i) := by
  refine Config.ext ?_ (funext fun e => e.elim)
  exact apply_simAct M n n' c.tapes V a

/-- **One simulated step**: one step of the clocked shadow from the image of a live configuration
of `M` (with the counter below the clock) is one step of `M`. -/
theorem lawT_one (n : Fin (M.time + 1)) (hn : n.val < M.time)
    (c : Config M.tapes Bool (Fin M.states) (Fin 0) x) {q : Fin M.states}
    (hq : c.tapes.state = some q) (V : Fin M.tapes → Finset ℤ) (s : σ) :
    lawT M O 1 (liftC M n c V) s =
      (lawM M 1 c).map fun r => (liftC M ⟨n.val + 1, by omega⟩ r.1
        (fun i => insert (c.tapes.workTapePos i) (V i)), s) := by
  unfold lawT lawM
  rw [law_succ_live _ _ 0 _ s (q := some (q, n)) (by simp [liftC, liftT, hq]),
    law_succ_live _ _ 0 _ () hq, PMF.map_bind]
  congr 1 with bit : 1
  have hw : (fun i => (liftC M n c V).tapes.workTapeSymbols (Fin.castAdd M.tapes i)) =
      c.tapes.workTapeSymbols := by
    funext i
    simp only [liftC, symbols_liftT, Fin.append_left]
  have hans : c.answerSymbols = Fin.elim0 := funext fun o => o.elim0
  have hin : (liftC M n c V).tapes.inputSymbol = c.tapes.inputSymbol := rfl
  simp only [csPTM, csTr, dif_pos hn, hw, hin]
  rw [hans]
  cases h : M.machine.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols Fin.elim0 bit with
  | step a sy mv =>
    simp only [stepLaw, law_zero, PMF.pure_map]
    rw [← liftC_step M n _ c V a sy mv]
    rfl
  | query o _ => exact o.elim0

theorem moveInputPos_zero' {n : ℕ} (p : Fin (n + 2)) : moveInputPos p 0 = p := by
  unfold moveInputPos
  dsimp only
  have := p.isLt
  rw [dif_pos (by simp)]
  ext
  simp

/-- The configurations after one step of a live configuration of `M`. -/
theorem mem_lawM_one (c : Config M.tapes Bool (Fin M.states) (Fin 0) x) {q : Fin M.states}
    (hq : c.tapes.state = some q) {r : Config M.tapes Bool (Fin M.states) (Fin 0) x × Unit}
    (hr : r ∈ (lawM M 1 c).support) :
    ∃ (a : Turing.Action M.tapes Bool (Fin M.states)) (sy : Fin 0 → Option Bool)
      (mv : Fin 0 → SignType), r.1 = c.step a sy mv := by
  unfold lawM at hr
  rw [law_succ_live _ _ 0 _ () hq] at hr
  obtain ⟨bit, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
  revert hr
  cases M.machine.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
  | step a sy mv =>
    intro hr
    simp only [stepLaw, law_zero, PMF.mem_support_pure_iff] at hr
    exact ⟨a, sy, mv, by rw [hr]⟩
  | query o _ => exact o.elim0

/-- **The simulation.** From the image of a configuration `c` of `M` satisfying the invariant
after `n` steps, `M.time - n + 1` steps of the clocked shadow halt, keep the oracle state, end in a
configuration ready to be cleared, and output what `M` outputs after `M.time - n` steps. -/
theorem law_sim (s : σ) : ∀ (j : ℕ) (n : Fin (M.time + 1))
    (c : Config M.tapes Bool (Fin M.states) (Fin 0) x) (V : Fin M.tapes → Finset ℤ),
    n.val + j = M.time → Inv M n c.tapes V →
    (∀ f ∈ (lawT M O (j + 1) (liftC M n c V) s).support,
        f.2 = s ∧ f.1.tapes.state = none ∧ Ready M M.time f.1.tapes) ∧
      (lawT M O (j + 1) (liftC M n c V) s).map (fun f => (f.1.tapes.output, f.2)) =
        (lawM M j c).map fun f => (f.1.tapes.output, s) := by
  intro j
  induction j with
  | zero =>
    intro n c V hn hinv
    rcases hc : c.tapes.state with _ | q
    · have hT : (liftC M n c V).tapes.state = none := by simp [liftC, liftT, hc]
      unfold lawT lawM
      rw [law_halted _ _ _ _ _ hT, law_zero]
      refine ⟨fun f hf => ?_, by simp [PMF.pure_map, liftC, liftT]⟩
      rw [PMF.mem_support_pure_iff] at hf
      subst hf
      exact ⟨rfl, hT, ready_of_inv M (inv_mono M hinv (by omega)) _ rfl rfl rfl⟩
    · have hT : (liftC M n c V).tapes.state = some (some (q, n)) := by simp [liftC, liftT, hc]
      have hnT : ¬ n.val < M.time := by omega
      unfold lawT lawM
      rw [law_succ_det _ _ 0 _ s hT (action := haltAct M) (symbol := fun e => e.elim)
        (move := fun e => e.elim) (fun bit => by simp [csPTM, csTr, dif_neg hnT]), law_zero,
        law_zero]
      refine ⟨fun f hf => ?_, by simp [PMF.pure_map, Config.step, haltAct, liftC, liftT]⟩
      rw [PMF.mem_support_pure_iff] at hf
      subst hf
      refine ⟨rfl, rfl, ready_of_inv M (n := n) (V := V) (inv_mono M hinv (by omega)) _ ?_ ?_ ?_⟩
      · simp [Config.step, haltAct, liftC, moveInputPos_zero']
      · funext l
        simp [Config.step, haltAct, liftC]
      · funext l
        simp [Config.step, haltAct, liftC]
  | succ j ih =>
    intro n c V hn hinv
    rcases hc : c.tapes.state with _ | q
    · have hT : (liftC M n c V).tapes.state = none := by simp [liftC, liftT, hc]
      unfold lawT lawM
      rw [law_halted _ _ _ _ _ hT, law_halted _ _ _ _ _ hc]
      refine ⟨fun f hf => ?_, by simp [PMF.pure_map, liftC, liftT]⟩
      rw [PMF.mem_support_pure_iff] at hf
      subst hf
      exact ⟨rfl, hT, ready_of_inv M (inv_mono M hinv (by omega)) _ rfl rfl rfl⟩
    · have hnT : n.val < M.time := by omega
      set n' : Fin (M.time + 1) := ⟨n.val + 1, by omega⟩
      set V' : Fin M.tapes → Finset ℤ := fun i => insert (c.tapes.workTapePos i) (V i)
      have hsplit : lawT M O (j + 1 + 1) (liftC M n c V) s =
          (lawM M 1 c).bind fun r => lawT M O (j + 1) (liftC M n' r.1 V') s := by
        rw [show j + 1 + 1 = 1 + (j + 1) by omega]
        unfold lawT
        rw [law_add]
        have := lawT_one M O n hnT c hc V s
        unfold lawT at this
        rw [this, PMF.bind_map]
        rfl
      have hinv' : ∀ r ∈ (lawM M 1 c).support, Inv M n' r.1.tapes V' := by
        intro r hr
        obtain ⟨a, sy, mv, he⟩ := mem_lawM_one M c hc hr
        rw [he]
        exact inv_apply M hinv a
      have hih : ∀ r ∈ (lawM M 1 c).support, _ :=
        fun r hr => ih n' r.1 V' (by simp only [n']; omega) (hinv' r hr)
      rw [hsplit]
      refine ⟨fun f hf => ?_, ?_⟩
      · obtain ⟨r, hr, hf⟩ := (PMF.mem_support_bind_iff _ _ _).mp hf
        exact (hih r hr).1 f hf
      · rw [PMF.map_bind]
        rw [Probability.PMF.bind_congr_on_support _ _ _ fun r hr => (hih r hr).2]
        unfold lawM
        rw [show j + 1 = 1 + j by omega, law_add, PMF.map_bind]

end Law

/-! ### The tidy run -/

section Main

/-- The program of the tidy run: sample the run of `M` on `x`. -/
noncomputable def sampleRun {Op : Type} (x : List Bool) :
    ProbOracleComp (fun _ : Op × List Bool => List Bool) (List Bool) :=
  ProbOracleComp.sample (M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time x)

theorem runWith_sampleRun {Op σ : Type} (O : Op × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) :
    ProbOracleComp.runWith O (sampleRun M x) s = (M.run x).map fun w => (w, s) := by
  unfold sampleRun
  rw [ProbOracleComp.runWith_sample]
  rfl

theorem run_eq_lawM (x : List Bool) :
    M.run x = (lawM M M.time (M.machine.initialConfig x)).map fun f => f.1.tapes.output := by
  rw [Machine.run_eq_runWith M (fun e : Fin 0 × List Bool => e.1.elim0) x ()]
  unfold Machine.runWith lawM
  rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

variable {x : List Bool} {σ : Type} (O : Empty × List Bool → StateT σ PMF (List Bool))

/-- The configuration after the marking step. -/
theorem lawT_mark (s : σ) (chs : Empty → Channel Bool) :
    lawT M O 1 ⟨wordsCfg x (some none) (fun _ => []) [], chs⟩ s =
      PMF.pure (liftC M 0 (M.machine.initialConfig x) (fun _ => ∅), s) := by
  unfold lawT
  rw [law_succ_det _ _ 0 _ s (q := none) rfl (action := markAct M) (symbol := fun e => e.elim)
    (move := fun e => e.elim) (fun bit => rfl), law_zero]
  congr 1
  refine Prod.ext ?_ rfl
  refine Config.ext ?_ (funext fun e => e.elim)
  simp only [Config.step, liftC, liftT, MultiTapeMachine.initialConfig, Cfg.init]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [Turing.Action.apply, markAct, moveInputPos_zero']
  · funext l y
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [Turing.Action.apply, markAct, Fin.append_left, wordsCfg, tapeOfList_nil]
    · simp only [Turing.Action.apply, markAct, Fin.append_right, wordsCfg, tapeOfList_nil]
      by_cases hy : y = 0
      · subst hy; simp [shadowTape]
      · simp [shadowTape, hy, Function.update_of_ne hy]
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;>
      simp only [Turing.Action.apply, markAct, Fin.append_left, Fin.append_right, wordsCfg] <;> rfl

/-- **The clocked shadow from the start**: `M.time + 2` steps halt, keep the oracle state, end in
a ready configuration, and output what `M` outputs. -/
theorem law_csPTM (s : σ) (chs : Empty → Channel Bool) :
    (∀ f ∈ (lawT M O (M.time + 2) ⟨wordsCfg x (some none) (fun _ => []) [], chs⟩ s).support,
        f.2 = s ∧ f.1.tapes.state = none ∧ Ready M M.time f.1.tapes) ∧
      (lawT M O (M.time + 2) ⟨wordsCfg x (some none) (fun _ => []) [], chs⟩ s).map
          (fun f => (f.1.tapes.output, f.2)) = (M.run x).map fun w => (w, s) := by
  have hsplit : lawT M O (M.time + 2) ⟨wordsCfg x (some none) (fun _ => []) [], chs⟩ s =
      lawT M O (M.time + 1) (liftC M 0 (M.machine.initialConfig x) (fun _ => ∅)) s := by
    unfold lawT
    rw [show M.time + 2 = 1 + (M.time + 1) by omega, law_add]
    have := lawT_mark M O (x := x) s chs
    unfold lawT at this
    rw [this, PMF.pure_bind]
  have hinv : Inv M (0 : Fin (M.time + 1)).val (M.machine.initialConfig x).tapes fun _ => ∅ :=
    inv_init M _ (fun _ => rfl) (fun _ _ => rfl) rfl
  obtain ⟨h1, h2⟩ := law_sim M O s M.time 0 (M.machine.initialConfig x) (fun _ => ∅)
    (by simp) hinv
  rw [hsplit]
  refine ⟨h1, ?_⟩
  rw [h2, run_eq_lawM, PMF.map_comp]
  rfl

/-- **The tidy run computes `M.run` tidily**: from blank work tapes, within `tidyTime M` steps,
`tidyP M` halts with blank work tapes, every head on the start cell and the input head rewound,
appends an output drawn from `M.run x`, and keeps the oracle state. -/
theorem computesTidily_tidyP (x : List Bool) :
    (tidyP M).ComputesTidily x (tidyTime M) (sampleRun M x) := by
  intro out₀
  refine MultiTapePTM.RunsWords.of_nil_output ?_
  intro σ O s cfg htapes _
  set cfg₀ : Config (M.tapes + M.tapes) Bool (CS M) Empty x :=
    ⟨wordsCfg x (some none) (fun _ => []) [], cfg.channels⟩
  have hleft : cfg = Sequential.left (MultiTapePTM.ofDeterministic (cleanD M)) cfg₀ := by
    refine Config.ext ?_ rfl
    rw [htapes]
    rfl
  obtain ⟨hA, hB⟩ := law_csPTM M O (x := x) s cfg.channels
  have hfin : ∀ r ∈ (lawT M O (M.time + 2) cfg₀ s).support,
      ProbOracleComp.runWith O ((MultiTapePTM.ofDeterministic (cleanD M)).runOracleConfigFrom
        (cleanTime M) (Sequential.start (MultiTapePTM.ofDeterministic (cleanD M)) r.1)) r.2 =
        PMF.pure (⟨wordsCfg x none (fun _ => []) r.1.tapes.output, r.1.channels⟩, r.2) := by
    intro r hr
    rw [MultiTapePTM.run_interpret_runOracleConfigFrom_ofDeterministic]
    refine congrArg (fun c => PMF.pure (c, r.2)) (Config.ext ?_ rfl)
    exact runFrom_cleanD M r.1.tapes (hA r hr).2.2
  have hrun := MultiTapePTM.run_interpret_runOracleConfigFrom_seq (csPTM M)
    (MultiTapePTM.ofDeterministic (cleanD M)) O cfg₀ (M.time + 2) (cleanTime M) s
    (fun r hr => (hA r hr).2.1)
    (fun r hr f hf => by
      rw [hfin r hr, PMF.mem_support_pure_iff] at hf
      rw [hf]
      rfl)
  dsimp only
  rw [hleft, show tidyTime M = M.time + 2 + cleanTime M from rfl]
  refine ⟨?_, fun _ _ e => e.elim⟩
  unfold tidyP
  rw [hrun]
  have hstep : ∀ r ∈ (lawT M O (M.time + 2) cfg₀ s).support,
      (ProbOracleComp.runWith O ((MultiTapePTM.ofDeterministic (cleanD M)).runOracleConfigFrom
        (cleanTime M) (Sequential.start (MultiTapePTM.ofDeterministic (cleanD M)) r.1)) r.2).map
          (fun p => (Sequential.right (State₀ := CS M) p.1, p.2)) =
        PMF.pure (Sequential.right (State₀ := CS M)
          (⟨wordsCfg x none (fun _ => []) r.1.tapes.output, r.1.channels⟩ :
            Config (M.tapes + M.tapes) Bool
              (ClearListState (List.finRange M.tapes).length ⊕ RewindState) Empty x), r.2) := by
    intro r hr
    rw [hfin r hr, PMF.pure_map]
  rw [show ProbOracleComp.runWith O ((csPTM M).runOracleConfigFrom (M.time + 2) cfg₀) s =
    lawT M O (M.time + 2) cfg₀ s from rfl]
  rw [Probability.PMF.bind_congr_on_support _ _ _ hstep]
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  rw [runWith_sampleRun, ← hB, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1

end Main

end Foundations.TidyRun
