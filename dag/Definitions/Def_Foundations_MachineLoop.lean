import Definitions.Def_Foundations_MachineRoutine
import Definitions.Def_Foundations_Iterate
import Definitions.Def_Foundations_MachineKit
import SigabaNeoStd.Machines.Prog.AppendWCost
import SigabaNeoStd.Machines.Pack.Det

/-!
# A loop that re-enters one copy of an arbitrary machine

`Def_Foundations_Iterate` composes `K` rounds "`M` on the first frame, then `R`" by unrolling them
with `Machine.andThenLin`; the description of the result holds `K` copies of `M` and its cost
bound is `iterFactor ^ K`. This file builds the **re-entrant loop**: one machine with **one copy**
of each of the closed machines `M`, `R`, `Q` (known only by their run laws and clocks), whose
control runs a counter loop. Its cost is linear in `K` and polynomial of a fixed degree in the
costs of `M`, `R`, `Q`.

## Building blocks

* `CRuns m t P F` (closed phases on stores, for every input word): `CRuns.seq`, `CRuns.branch`,
  `CRuns.mono`, `CRuns.congr`, `cruns_halt`, `cruns_prog`/`cruns_prog_ubp` (compiled framed tape
  programs, with uniform bounds `Kit.XUBP`), `cruns_mach` (the tidy machine phase `machPhase` of
  `Def_Foundations_MachineRoutine`: `M` run cleanly with an exact clock, its tapes cleared, so it
  can be re-entered).
* **`CRuns.loop`** (store-level law of the loop `loopPTM c m`, cslib-frontier's
  `repeatUntilBlank` behind a blank test): if the body realizes `F` on the stores with `I` and a
  non-blank counter `c`, keeps `I` and drops one counter bit per round, then from `I s` with
  `|s c| ≤ K` the loop realizes `OracleComp.iterate |s c| F s` within `K · (t + 1) + 2` steps.

## The loop machine `loopMachine M R Q N K`

Tapes: the phases of `M`, `R`, `Q` (`2 · tapes + 3` each) and six loop tapes (state word `stT`,
counter `cnT`, four scratch tapes): `2 (M.tapes + R.tapes + Q.tapes) + 15` tapes. The machine loads
its input `x` on `stT`, writes `K` ones on `cnT` (`prog0`), and runs `K` rounds of the body
`prog1 ; machPhase M ; prog2 ; machPhase R ; prog3`:

* `prog1`: the state word `frame u ++ rest`: `u` to the input of `M` (`unfrP`);
* `M` on `u`, output `w`;
* `prog2`: `frame w ++ rest` to the input of `R` (`frP`, two `appT`), the other tapes cleared;
* `R`, output `y`; `prog3`: `y` is the new state word, one counter bit dropped;

then `prog4` moves the state word to `Q`, runs `Q` and emits its output.

## Main results

* **`run_loopMachine`**: with a kernel `step` and an *indexed* invariant `Inv j` (`j` rounds
  left) such that every `x` with `Inv (j+1) x` is `frame u ++ rest` with
  `(M.run u).bind (fun w => R.run (frame w ++ rest)) = step x`, and `step` maps `Inv (j+1)` into
  `Inv j`: on `x` with `Inv K x` and `|x| ≤ N`,
  `(loopMachine M R Q N K).run x = (kpow step K x).bind Q.run`. No length bound on the
  intermediate words is needed (they are outputs of `R`, at most `R.time` long).
* `run_loopMachine_eq_iterate`: a drop-in replacement for `Iterate.iterate M R Q n K` under the
  hypotheses of `Iterate.run_iterate_of`.
* `deterministic_loopMachine`.
* **Cost.** `cost_loopMachine` (exact: `loopTime + 6 · loopStates · 3^tapes · entryBits`),
  `states_loopMachine`, `loopStates_le` (`≤ 60 K + machStates M + machStates R + machStates Q +
  4000`), **`loopTime_le`**: `loopTime ≤ K · (machTime M + machTime R + 7000 D²) + machTime Q +
  100 D²` with `D = N + K + M.time + R.time + Q.time + 1` and
  `machTime A ≤ (5 A.tapes + 8)(A.time + 1) + 10` (`machTime_le`): linear in `K` and in the clocks
  of the machine phases, quadratic only through the tape programs that move the words.
  `cost_loopMachine_le`: `cost ≤ loopTime + 6 S · 3^15 · (descLen M · descLen R · descLen Q)² ·
  (64 + 8 (M.tapes + R.tapes + Q.tapes) + S)`. **`cost_loopMachine_le_pow`**:
  `cost ≤ loopC R Q N K · cost(M)^6`, `loopC` explicit in `R, Q, N, K` (polynomial in `K`).

**Why degree 6 and not 1.** The description of any machine running `M` as a sub-phase must hold
`M`'s table; `machPhase` (the tidy run) needs `M.states · (M.time + 1)` control states (an exact
clock) and `2 · M.tapes + 3` tapes, so `3^tapes` is squared: the description of the loop machine
is `O(states(M) · time(M) · descLen(M)^2 · …)`. A cost linear in `cost(M)` would need a phase
reusing `M`'s tapes without shadows and without a clock in the control.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MLoop

open SigabaNeo SigabaNeo.Tape Cslib Turing MultiTapeMachine MultiTapeTM MultiTapePTM
  Foundations.TidyRun Foundations.MRoutine

/-! ### Closed phases on stores, for every input word -/

section CRuns

variable {n : ℕ}

/-- **A closed phase on stores**: from every store `s` with `P s`, whatever the input word and the
output already written, the machine halts within `t` steps, its new store drawn from `F s`,
writing no output. -/
def CRuns {S : Type} (m : MultiTapePTM n Bool S Empty) (t : ℕ) (P : Store n → Prop)
    (F : Store n → ProbComp (Store n)) : Prop :=
  ∀ (x out₀ : List Bool) (s : Store n), P s →
    m.RunsWords x s out₀ t (ProbOracleComp.sample (F s)) id (fun _ => [])

theorem CRuns.mono {S : Type} {m : MultiTapePTM n Bool S Empty} {t t' : ℕ}
    {P P' : Store n → Prop} {F : Store n → ProbComp (Store n)}
    (h : CRuns m t P F) (ht : t ≤ t') (hP : ∀ s, P' s → P s) : CRuns m t' P' F :=
  fun x o s hs => (h x o s (hP s hs)).mono ht

theorem CRuns.congr {S : Type} {m : MultiTapePTM n Bool S Empty} {t : ℕ}
    {P : Store n → Prop} {F G : Store n → ProbComp (Store n)}
    (h : CRuns m t P F) (hFG : ∀ s, P s → F s = G s) : CRuns m t P G :=
  fun x o s hs => by rw [← hFG s hs]; exact h x o s hs

/-- **Sequencing.** -/
theorem CRuns.seq {S₁ S₂ : Type} {m₁ : MultiTapePTM n Bool S₁ Empty}
    {m₂ : MultiTapePTM n Bool S₂ Empty} {t₁ t₂ : ℕ} {P Q : Store n → Prop}
    {F G : Store n → ProbComp (Store n)}
    (h₁ : CRuns m₁ t₁ P F) (h₂ : CRuns m₂ t₂ Q G)
    (hPQ : ∀ s, P s → ∀ a ∈ (ProbComp.eval (F s)).support, Q a) :
    CRuns (m₁.seq m₂) (t₁ + t₂) P (fun s => F s >>= G) :=
  fun x o s hs => RunsWords.seqStore (h₁ x o s hs) (fun a ha => h₂ x o a (hPQ s hs a ha))

/-- **Branching on a blank tape.** -/
theorem CRuns.branch {S₁ S₂ : Type} {m₁ : MultiTapePTM n Bool S₁ Empty}
    {m₂ : MultiTapePTM n Bool S₂ Empty} {t : ℕ} {P₁ P₂ : Store n → Prop}
    {F G : Store n → ProbComp (Store n)} (i : Fin n) (h₁ : CRuns m₁ t P₁ F)
    (h₂ : CRuns m₂ t P₂ G) :
    CRuns (MultiTapePTM.branch i m₁ m₂) (t + 1)
      (fun s => (s i ≠ [] → P₁ s) ∧ (s i = [] → P₂ s))
      (fun s => if s i = [] then G s else F s) := by
  intro x o s hs
  dsimp only
  by_cases hi : s i = []
  · rw [if_pos hi]
    exact RunsWords.branch_nil i m₁ hi (h₂ x o s (hs.2 hi))
  · rw [if_neg hi]
    exact RunsWords.branch_ne_nil i m₂ hi (h₁ x o s (hs.1 hi))

/-- The halting machine does nothing in one step. -/
theorem cruns_halt : CRuns (ofDeterministic (haltTM n)) 1 (fun _ => True) pure :=
  fun x o s _ => runsWords_of_runFrom (haltTM_runFrom x s o)

/-- **A compiled framed program**, from stores fitting `ℓ`. -/
theorem cruns_prog (p : XProg n) (hp : p.WF) (ℓ : Fin n → ℕ) :
    CRuns (XProg.compile p) (XProg.timeBoundT p ℓ) (fun s => Fits s ℓ) (XProg.denote p) :=
  fun x o s hs => XProg.compile_runsWordsT p hp x ℓ s o hs

/-- **A compiled framed program with a uniform bound**: from stores at most `M` long it takes at
most `T` steps. -/
theorem cruns_prog_ubp (p : XProg n) (hp : p.WF) {M T M' : ℕ} (h : Kit.XUBP p M T M') :
    CRuns (XProg.compile p) T (fun s => ∀ i, (s i).length ≤ M) (XProg.denote p) :=
  fun x o s hs => (cruns_prog p hp (fun _ => M) x o s hs).mono (h _ fun _ => le_rfl).1

/-- **The machine phase**: `M` on the word of tape `e (inW M)`, its output on `e (outW M)`. -/
theorem cruns_mach (M : Machine) (e : Fin (mTapes M) ↪ Fin n) :
    CRuns (machPhase M e) (machTime M) (fun s => ∀ j, j ≠ inW M → s (e j) = [])
      fun s => (fun w => Function.update s (e (outW M)) w) <$>
        M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (s (e (inW M))) := by
  intro x o s hs
  have h := (runsWords_machPhase M e s hs x o).of_map (fun w => Function.update s (e (outW M)) w)
    id (fun _ => [])
  unfold sampleRun at h
  rw [ProbOracleComp.sample_map]
  exact h

theorem eval_machine_run (M : Machine) (w : List Bool) :
    ProbComp.eval (M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time w) =
      M.run w := rfl

end CRuns

/-! ### The loop -/

section Loop

variable {n : ℕ}

/-- **The loop on a counter tape `c`**: if tape `c` is blank, halt; otherwise repeat `m` until
tape `c` is blank. -/
noncomputable def loopPTM {S : Type} (c : Fin n) (m : MultiTapePTM n Bool S Empty) :
    MultiTapePTM n Bool (Option ((S ⊕ Unit) ⊕ Unit)) Empty :=
  MultiTapePTM.branch c (MultiTapePTM.repeatUntilBlank c m) (ofDeterministic (haltTM n))

/-- **The store-level law of the loop.** If the body `m` realizes `F` from the stores satisfying
`I`, and each round on a store with a non-blank counter keeps `I` and shortens the counter by one
bit, then the loop, from a store satisfying `I` with a counter of at most `K` bits, runs `F`
`|s c|` times, within `K · (t + 1) + 2` steps. -/
theorem CRuns.loop {S : Type} (c : Fin n) {m : MultiTapePTM n Bool S Empty} {t : ℕ}
    {I : Store n → Prop} {F : Store n → ProbComp (Store n)}
    (h : CRuns m t (fun s => I s ∧ s c ≠ []) F)
    (hdec : ∀ s, I s → s c ≠ [] → ∀ s' ∈ (ProbComp.eval (F s)).support,
      I s' ∧ (s' c).length + 1 = (s c).length)
    (K : ℕ) :
    CRuns (loopPTM c m) (K * (t + 1) + 2) (fun s => I s ∧ (s c).length ≤ K)
      (fun s => OracleComp.iterate (s c).length F s) := by
  intro x o s ⟨hI, hK⟩
  by_cases h0 : s c = []
  · have hh := RunsWords.branch_nil c (MultiTapePTM.repeatUntilBlank c m) h0 (cruns_halt x o s trivial)
    simp only [h0, List.length_nil, OracleComp.iterate_zero]
    exact hh.mono (by omega)
  · set L := (s c).length with hL
    have hpos : 0 < L := List.length_pos_iff.mpr h0
    have hloop := RunsWords.repeatUntilBlank c (body := m) (x := x) (out₀ := o) (t := t)
      (rounds := L - 1) (s₀ := s) (ws := id) Function.injective_id
      (step := fun u => ProbOracleComp.sample (F u)) (last := fun u => ProbOracleComp.sample (F u))
      (fun j u => I u ∧ (u c).length = L - j) ⟨hI, by simp [hL]⟩
      (fun j _ u hu => h x o u ⟨hu.1, by
        intro he; have := hu.2; rw [he] at this; simp at this; omega⟩)
      (fun u hu => h x o u ⟨hu.1, by
        intro he; have := hu.2; rw [he] at this; simp at this; omega⟩)
      (fun j hj u hu OS oracle st st' u' hu' => by
        have hu'' := mem_support_of_runWith_sample hu'
        have hne : u c ≠ [] := by
          intro he; have := hu.2; rw [he] at this; simp at this; omega
        obtain ⟨h1, h2⟩ := hdec u hu.1 hne u' hu''
        refine ⟨⟨h1, by omega⟩, ?_⟩
        show u' c ≠ []
        intro he; rw [he] at h2; simp at h2; omega)
      (fun u hu OS oracle st st' u' hu' => by
        have hu'' := mem_support_of_runWith_sample hu'
        have hne : u c ≠ [] := by
          intro he; have := hu.2; rw [he] at this; simp at this; omega
        obtain ⟨_, h2⟩ := hdec u hu.1 hne u' hu''
        show u' c = []
        rw [← List.length_eq_zero_iff]; omega)
    have hb := RunsWords.branch_ne_nil c (ofDeterministic (haltTM n)) h0 hloop
    have hprog : (OracleComp.iterate (L - 1) (fun u => ProbOracleComp.sample (F u)) s >>=
        fun u => ProbOracleComp.sample (F u) :
          ProbOracleComp (fun _ : Empty × List Bool => List Bool) (Store n)) =
        ProbOracleComp.sample (OracleComp.iterate L F s) := by
      rw [← OracleComp.iterate_succ, Nat.sub_add_cancel hpos, sample_iterate]
    rw [hprog] at hb
    refine hb.mono ?_
    have : (L - 1 + 1) * (t + 1) ≤ K * (t + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

end Loop

/-! ### Helpers on programs -/

section Progs

variable {k : ℕ}

theorem length_le_time_of_mem_run (M : Machine) (x w : List Bool) (hw : w ∈ (M.run x).support) :
    w.length ≤ M.time := by
  refine length_le_of_sampleRun M noO () x w () ?_
  rw [runWith_sampleRun]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩

/-- `appT` relabelled: append tape `u 1` to tape `u 0` through the scratch tapes `u 2`, `u 3`. -/
def appP : Prog 4 := Prog.appT 0 1 2 3

theorem run_map_appP {u : Fin 4 → Fin k} (hu : Function.Injective u) (s : Store k) :
    Prog.run (Prog.map u appP) s =
      Function.update (Function.update (Function.update s (u 0) (s (u 0) ++ s (u 1))) (u 2) [])
        (u 3) [] := by
  rw [Prog.run_map hu, appP, Prog.run_appT (by decide) (by decide) (by decide) (s ∘ u),
    extend_update hu, extend_update hu, extend_update hu, extend_comp_self]
  rfl

theorem wf_appP : appP.WF := Prog.wf_appT (by decide) (by decide)

theorem coinFree_appP : appP.CoinFree := Prog.coinFree_appT _ _ _ _

/-- The time of `appP` from tapes at most `M`. -/
def appTime (M : ℕ) : ℕ := (4 * M + 6) * (2 * (2 * M) + 5)

theorem ubp_appP (M : ℕ) : Prog.UBP appP M (appTime M) (2 * M) := by
  intro ℓ hℓ
  have h := Prog.appT_bounds (o := (0 : Fin 4)) (x := 1) (a := 2) (b := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) ℓ (S := 2 * M) (fun t => by have := hℓ t; omega)
    (by have := hℓ 0; have := hℓ 1; omega)
  refine ⟨h.1.trans ?_, fun t => (h.2 t).trans ?_⟩
  · unfold appTime; have := hℓ 1; gcongr
  · split_ifs
    · have := hℓ 0; have := hℓ 1; omega
    · have := hℓ 1; omega
    · omega
    · have := hℓ t; omega

theorem denote_frame {m : ℕ} (e : Fin m ↪ Fin k) (p : Prog m) (hp : p.CoinFree) (s : Store k) :
    (XProg.frame e (.prog p)).denote s = pure (Prog.run (Prog.map e p) s) :=
  Kit.denote_eq_run_flat_of_coinFree (XProg.frame e (.prog p)) hp s

theorem denote_eq_run_flat_of_coinFree' (p : XProg k) (hp : p.CoinFree) (s : Store k) :
    p.denote s = pure (Prog.run (XProg.flat p) s) := Kit.denote_eq_run_flat_of_coinFree p hp s

theorem denote_prog (p : Prog k) (hp : p.CoinFree) (s : Store k) :
    (XProg.prog p).denote s = pure (Prog.run p s) :=
  Kit.denote_eq_run_flat_of_coinFree (XProg.prog p) hp s

theorem xubp_frame' {m : ℕ} (e : Fin m ↪ Fin k) {p : Prog m} {M T M' : ℕ} (h : Prog.UBP p M T M')
    (hM : M ≤ M') : Kit.XUBP (XProg.frame e (.prog p)) M T M' :=
  Kit.xubp_frame e (Kit.xubp_prog h) hM

end Progs

/-! ### The layout of the loop machine -/

section Layout

variable (M R Q : Machine)

/-- The tapes: those of the phases of `M`, `R`, `Q`, then six tapes of the loop (the state word,
the counter, four scratch tapes). -/
abbrev nT : ℕ := mTapes M + mTapes R + mTapes Q + 6

/-- The six tapes of the loop. -/
def tX (i : Fin 6) : Fin (nT M R Q) :=
  ⟨mTapes M + mTapes R + mTapes Q + i, by unfold nT; omega⟩

/-- The tapes of the phase of `M`. -/
def eM : Fin (mTapes M) ↪ Fin (nT M R Q) :=
  ⟨fun j => ⟨j, by unfold nT; omega⟩, fun i j h => by simpa [Fin.ext_iff] using h⟩

/-- The tapes of the phase of `R`. -/
def eR : Fin (mTapes R) ↪ Fin (nT M R Q) :=
  ⟨fun j => ⟨mTapes M + j, by unfold nT; omega⟩, fun i j h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

/-- The tapes of the phase of `Q`. -/
def eQ : Fin (mTapes Q) ↪ Fin (nT M R Q) :=
  ⟨fun j => ⟨mTapes M + mTapes R + j, by unfold nT; omega⟩, fun i j h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

theorem mTapes_eq (A : Machine) : mTapes A = 2 * A.tapes + 3 := by unfold mTapes; omega

theorem val_inW (A : Machine) : (inW A).val = 2 * A.tapes + 1 := by
  simp [inW]; omega

theorem val_outW (A : Machine) : (outW A).val = 2 * A.tapes := by
  simp [outW]; omega

theorem val_tX (i : Fin 6) : (tX M R Q i).val = mTapes M + mTapes R + mTapes Q + i := rfl
theorem val_eM (j : Fin (mTapes M)) : (eM M R Q j).val = j := rfl
theorem val_eR (j : Fin (mTapes R)) : (eR M R Q j).val = mTapes M + j := rfl
theorem val_eQ (j : Fin (mTapes Q)) : (eQ M R Q j).val = mTapes M + mTapes R + j := rfl

theorem eM_ne_eR (a : Fin (mTapes M)) (b : Fin (mTapes R)) : eM M R Q a ≠ eR M R Q b := by
  intro h; have := congrArg Fin.val h; simp only [val_eM, val_eR] at this; omega
theorem eM_ne_eQ (a : Fin (mTapes M)) (b : Fin (mTapes Q)) : eM M R Q a ≠ eQ M R Q b := by
  intro h; have := congrArg Fin.val h; simp only [val_eM, val_eQ] at this; omega
theorem eR_ne_eQ (a : Fin (mTapes R)) (b : Fin (mTapes Q)) : eR M R Q a ≠ eQ M R Q b := by
  intro h; have := congrArg Fin.val h; simp only [val_eR, val_eQ] at this; omega
theorem eM_ne_tX (a : Fin (mTapes M)) (i : Fin 6) : eM M R Q a ≠ tX M R Q i := by
  intro h; have := congrArg Fin.val h; simp only [val_eM, val_tX] at this; omega
theorem eR_ne_tX (a : Fin (mTapes R)) (i : Fin 6) : eR M R Q a ≠ tX M R Q i := by
  intro h; have := congrArg Fin.val h; simp only [val_eR, val_tX] at this; omega
theorem eQ_ne_tX (a : Fin (mTapes Q)) (i : Fin 6) : eQ M R Q a ≠ tX M R Q i := by
  intro h; have := congrArg Fin.val h; simp only [val_eQ, val_tX] at this; omega
theorem eR_ne_eM (a : Fin (mTapes R)) (b : Fin (mTapes M)) : eR M R Q a ≠ eM M R Q b :=
  fun h => eM_ne_eR M R Q b a h.symm
theorem eQ_ne_eM (a : Fin (mTapes Q)) (b : Fin (mTapes M)) : eQ M R Q a ≠ eM M R Q b :=
  fun h => eM_ne_eQ M R Q b a h.symm
theorem eQ_ne_eR (a : Fin (mTapes Q)) (b : Fin (mTapes R)) : eQ M R Q a ≠ eR M R Q b :=
  fun h => eR_ne_eQ M R Q b a h.symm
theorem tX_ne_eM (i : Fin 6) (a : Fin (mTapes M)) : tX M R Q i ≠ eM M R Q a :=
  fun h => eM_ne_tX M R Q a i h.symm
theorem tX_ne_eR (i : Fin 6) (a : Fin (mTapes R)) : tX M R Q i ≠ eR M R Q a :=
  fun h => eR_ne_tX M R Q a i h.symm
theorem tX_ne_eQ (i : Fin 6) (a : Fin (mTapes Q)) : tX M R Q i ≠ eQ M R Q a :=
  fun h => eQ_ne_tX M R Q a i h.symm
theorem tX_inj (i j : Fin 6) : tX M R Q i = tX M R Q j ↔ i = j := by
  constructor
  · intro h; have := congrArg Fin.val h; simp only [val_tX] at this; exact Fin.ext (by omega)
  · rintro rfl; rfl
theorem outW_ne_inW (A : Machine) : outW A ≠ inW A := fun h => inW_ne_outW A h.symm

/-- The state word. -/
abbrev stT : Fin (nT M R Q) := tX M R Q 0
/-- The counter. -/
abbrev cnT : Fin (nT M R Q) := tX M R Q 1

/-- The clean store: the word `x` on the state tape, `j` ones on the counter, blank elsewhere. -/
def cl (x : List Bool) (j : ℕ) : Store (nT M R Q) :=
  Function.update (Function.update (fun _ => []) (stT M R Q) x) (cnT M R Q)
    (List.replicate j true)

/-- The frame reader: from the state tape to the input of `M` (counter and flag: scratch). -/
def u1 : Fin 4 ↪ Fin (nT M R Q) :=
  ⟨![stT M R Q, eM M R Q (inW M), tX M R Q 2, tX M R Q 3], by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.ext_iff, mTapes_eq, val_tX, val_eM, val_inW] <;> omega⟩

/-- Framing the output of `M`. -/
def u2 : Fin 3 ↪ Fin (nT M R Q) :=
  ⟨![eM M R Q (outW M), tX M R Q 2, tX M R Q 3], by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.ext_iff, mTapes_eq, val_tX, val_eM, val_outW] <;> omega⟩

/-- Appending the framed output of `M` to the input of `R`. -/
def u3 : Fin 4 ↪ Fin (nT M R Q) :=
  ⟨![eR M R Q (inW R), eM M R Q (outW M), tX M R Q 4, tX M R Q 5], by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.ext_iff, mTapes_eq, val_tX, val_eM, val_eR, val_outW, val_inW] <;> omega⟩

/-- Appending the rest of the state word to the input of `R`. -/
def u4 : Fin 4 ↪ Fin (nT M R Q) :=
  ⟨![eR M R Q (inW R), stT M R Q, tX M R Q 4, tX M R Q 5], by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.ext_iff, mTapes_eq, val_tX, val_eR, val_inW] <;> omega⟩

theorem u1_0 : u1 M R Q 0 = stT M R Q := rfl
theorem u1_1 : u1 M R Q 1 = eM M R Q (inW M) := rfl
theorem u1_2 : u1 M R Q 2 = tX M R Q 2 := rfl
theorem u1_3 : u1 M R Q 3 = tX M R Q 3 := rfl
theorem u2_0 : u2 M R Q 0 = eM M R Q (outW M) := rfl
theorem u2_1 : u2 M R Q 1 = tX M R Q 2 := rfl
theorem u2_2 : u2 M R Q 2 = tX M R Q 3 := rfl
theorem u3_0 : u3 M R Q 0 = eR M R Q (inW R) := rfl
theorem u3_1 : u3 M R Q 1 = eM M R Q (outW M) := rfl
theorem u3_2 : u3 M R Q 2 = tX M R Q 4 := rfl
theorem u3_3 : u3 M R Q 3 = tX M R Q 5 := rfl
theorem u4_0 : u4 M R Q 0 = eR M R Q (inW R) := rfl
theorem u4_1 : u4 M R Q 1 = stT M R Q := rfl
theorem u4_2 : u4 M R Q 2 = tX M R Q 4 := rfl
theorem u4_3 : u4 M R Q 3 = tX M R Q 5 := rfl

/-- **Before `M`**: move the first frame of the state word to the input of `M`. -/
def prog1 : XProg (nT M R Q) := .frame (u1 M R Q) (.prog Prog.unfrP)

/-- **Between `M` and `R`**: the input of `R` is `frame w ++ rest`; clear the other tapes. -/
def prog2 : XProg (nT M R Q) :=
  .seq (.frame (u2 M R Q) (.prog Prog.frP)) <|
  .seq (.frame (u3 M R Q) (.prog appP)) <|
  .seq (.frame (u4 M R Q) (.prog appP)) <|
  .prog (.seq (.prim (.clear (stT M R Q))) (.seq (.prim (.clear (eM M R Q (outW M))))
    (.prim (.clear (eM M R Q (inW M))))))

/-- **After `R`**: its output is the new state word; drop one bit of the counter. -/
def prog3 : XProg (nT M R Q) :=
  .prog (.seq (.prim (.copy (stT M R Q) (eR M R Q (outW R)))) (.seq
    (.prim (.clear (eR M R Q (outW R)))) (.seq (.prim (.clear (eR M R Q (inW R))))
    (.prim (.tail (cnT M R Q))))))

/-- **Setup**: write `K` ones on the counter. -/
def prog0 (K : ℕ) : XProg (nT M R Q) := .prog (Prog.snocN (cnT M R Q) true K)

/-- **After the loop**: move the state word to the input of `Q`. -/
def prog4 : XProg (nT M R Q) :=
  .prog (.seq (.prim (.copy (eQ M R Q (inW Q)) (stT M R Q))) (.prim (.clear (stT M R Q))))

end Layout

/-! ### One round on explicit stores -/

section Round

variable (M R Q : Machine)

/-- After `prog1`: the rest of the state word, `u` on the input of `M`. -/
def S1 (rest u : List Bool) (j : ℕ) : Store (nT M R Q) :=
  Function.update (cl M R Q rest j) (eM M R Q (inW M)) u

/-- After `prog2`: `frame w ++ rest` on the input of `R`. -/
def S3 (rest w : List Bool) (j : ℕ) : Store (nT M R Q) :=
  Function.update (cl M R Q [] j) (eR M R Q (inW R)) (MultiTapeTM.frame w ++ rest)

theorem run_prog1 (u rest : List Bool) (j : ℕ) :
    Prog.run (XProg.flat (prog1 M R Q)) (cl M R Q (MultiTapeTM.frame u ++ rest) j) =
      S1 M R Q rest u j := by
  have h := Kit.run_map_unfrP (u1 M R Q).injective (cl M R Q (MultiTapeTM.frame u ++ rest) j) u
    rest (by simp [u1_0, cl, Function.update_apply, Fin.ext_iff, val_tX]) (by simp [u1_3, cl, Function.update_apply, Fin.ext_iff, val_tX])
  refine h.trans ?_
  funext t
  simp only [u1_0, u1_1, u1_2, S1, cl, Function.update_apply, Fin.ext_iff,
    val_tX, val_eM, val_inW, mTapes_eq]
  split_ifs <;> first | rfl | omega | simp_all

theorem run_prog2 (rest u w : List Bool) (j : ℕ) :
    Prog.run (XProg.flat (prog2 M R Q))
        (Function.update (S1 M R Q rest u j) (eM M R Q (outW M)) w) = S3 M R Q rest w j := by
  simp only [prog2, XProg.flat, Prog.run_seq]
  rw [Kit.run_map_frP (u2 M R Q).injective _ (by
    simp [u2_2, S1, cl, Function.update_apply, eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, inW_ne_outW, outW_ne_inW, tX_inj])]
  rw [run_map_appP (u3 M R Q).injective, run_map_appP (u4 M R Q).injective]
  simp only [Prog.run_prim, Prim.apply]
  funext t
  simp only [u2_0, u2_1, u3_0, u3_1, u3_2, u3_3, u4_0, u4_1, u4_2, u4_3, S1, S3, cl,
    Function.update_apply, eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, inW_ne_outW, outW_ne_inW, tX_inj, EmbeddingLike.apply_eq_iff_eq]
  simp
  split_ifs <;> simp_all [eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, tX_inj]

theorem run_prog3 (rest w y : List Bool) (j : ℕ) :
    Prog.run (XProg.flat (prog3 M R Q))
        (Function.update (S3 M R Q rest w j) (eR M R Q (outW R)) y) = cl M R Q y (j - 1) := by
  simp only [prog3, XProg.flat, Prog.run_seq, Prog.run_prim, Prim.apply]
  funext t
  simp only [S3, cl, Function.update_apply, eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, inW_ne_outW, outW_ne_inW, tX_inj, EmbeddingLike.apply_eq_iff_eq]
  simp [List.tail_replicate]
  split_ifs <;> simp_all [eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, inW_ne_outW, outW_ne_inW, tX_inj]

/-- The store before `Q`: the final state word on the input of `Q`. -/
def S5 (y : List Bool) : Store (nT M R Q) := Function.update (fun _ => []) (eQ M R Q (inW Q)) y

theorem run_prog4 (y : List Bool) :
    Prog.run (XProg.flat (prog4 M R Q)) (cl M R Q y 0) = S5 M R Q y := by
  simp only [prog4, XProg.flat, Prog.run_seq, Prog.run_prim, Prim.apply]
  funext t
  simp only [S5, cl, Function.update_apply, eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, inW_ne_outW, outW_ne_inW, tX_inj, EmbeddingLike.apply_eq_iff_eq]
  simp
  split_ifs <;> simp_all [eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, inW_ne_outW, outW_ne_inW, tX_inj]

theorem run_prog0 (x : List Bool) (K : ℕ) :
    Prog.run (XProg.flat (prog0 M R Q K)) (inputStore (stT M R Q) x) = cl M R Q x K := by
  simp only [prog0, XProg.flat, Prog.run_snocN]
  funext t
  simp only [inputStore, cl, Function.update_apply, eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, inW_ne_outW, outW_ne_inW, tX_inj]
  simp

theorem S1_blank (rest u : List Bool) (j : ℕ) :
    ∀ jj, jj ≠ inW M → S1 M R Q rest u j (eM M R Q jj) = [] := by
  intro jj hjj
  simp [S1, cl, Function.update_apply, eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, inW_ne_outW, outW_ne_inW, tX_inj, hjj]

theorem S1_in (rest u : List Bool) (j : ℕ) : S1 M R Q rest u j (eM M R Q (inW M)) = u := by
  simp [S1]

theorem S3_blank (rest w : List Bool) (j : ℕ) :
    ∀ jj, jj ≠ inW R → S3 M R Q rest w j (eR M R Q jj) = [] := by
  intro jj hjj
  simp [S3, cl, Function.update_apply, eM_ne_eR, eM_ne_eQ, eR_ne_eQ, eM_ne_tX, eR_ne_tX, eQ_ne_tX, eR_ne_eM, eQ_ne_eM, eQ_ne_eR,
      tX_ne_eM, tX_ne_eR, tX_ne_eQ, inW_ne_outW, outW_ne_inW, tX_inj, hjj]

theorem S3_in (rest w : List Bool) (j : ℕ) :
    S3 M R Q rest w j (eR M R Q (inW R)) = MultiTapeTM.frame w ++ rest := by
  simp [S3]

theorem S5_blank (y : List Bool) : ∀ jj, jj ≠ inW Q → S5 M R Q y (eQ M R Q jj) = [] := by
  intro jj hjj
  simp [S5, Function.update_apply, hjj]

theorem S5_in (y : List Bool) : S5 M R Q y (eQ M R Q (inW Q)) = y := by simp [S5]

theorem cl_cnt (x : List Bool) (j : ℕ) : cl M R Q x j (cnT M R Q) = List.replicate j true := by
  simp [cl]

end Round

/-! ### The body of the loop -/

section Body

variable (M R Q : Machine)

theorem wf_prog1 : (prog1 M R Q).WF := Prog.wf_unfrP
theorem wf_prog2 : (prog2 M R Q).WF :=
  ⟨Prog.wf_frP, wf_appP, wf_appP, trivial, trivial, trivial⟩
theorem wf_prog3 : (prog3 M R Q).WF := ⟨trivial, trivial, trivial, trivial⟩
theorem wf_prog4 : (prog4 M R Q).WF := ⟨trivial, trivial⟩
theorem wf_prog0 (K : ℕ) : (prog0 M R Q K).WF := Prog.wf_snocN _ _ K

theorem coinFree_prog1 : (prog1 M R Q).CoinFree := Prog.coinFree_unfrP
theorem coinFree_prog2 : (prog2 M R Q).CoinFree := rfl
theorem coinFree_prog3 : (prog3 M R Q).CoinFree := rfl
theorem coinFree_prog4 : (prog4 M R Q).CoinFree := rfl
theorem coinFree_prog0 (K : ℕ) : (prog0 M R Q K).CoinFree := Prog.coinFree_snocN _ _ K

/-- The time of `prog2` from tapes at most `B`. -/
def time2 (B : ℕ) : ℕ :=
  Prog.frT B + appTime (3 * B + 1) + appTime (2 * (3 * B + 1)) +
    3 * (2 * (4 * (3 * B + 1) + 1) + 3)

/-- The time of `prog3` from tapes at most `B`. -/
def time3 (B : ℕ) : ℕ := 4 * (2 * (B + 1) + 3)

theorem xubp_prog1 (B : ℕ) : Kit.XUBP (prog1 M R Q) B (Prog.unfrT B) (2 * B) :=
  xubp_frame' _ (Prog.ubp_unfrP B) (by omega)

theorem xubp_prog2 (B : ℕ) : Kit.XUBP (prog2 M R Q) B (time2 B) (4 * (3 * B + 1)) := by
  have h1 := xubp_frame' (u2 M R Q) (Prog.ubp_frP B) (by omega)
  have h2 := xubp_frame' (u3 M R Q) (ubp_appP (3 * B + 1)) (by omega)
  have h3 := xubp_frame' (u4 M R Q) (ubp_appP (2 * (3 * B + 1))) (by omega)
  have h4 : Kit.XUBP (XProg.prog (.seq (.prim (.clear (stT M R Q))) (.seq
      (.prim (.clear (eM M R Q (outW M)))) (.prim (.clear (eM M R Q (inW M)))))))
      (4 * (3 * B + 1)) (3 * (2 * (4 * (3 * B + 1) + 1) + 3)) (4 * (3 * B + 1)) :=
    Kit.xubp_prog (((Prog.ubp_prim0 _ rfl _).seq ((Prog.ubp_prim0 _ rfl _).seq
      (Prog.ubp_prim0 _ rfl _))).mono (by omega) le_rfl)
  have := h1.seq (h2.seq ((h3.mono le_rfl (by omega : 2 * (2 * (3 * B + 1)) ≤ 4 * (3 * B + 1))).seq h4))
  exact this.mono (by unfold time2; omega) le_rfl

theorem xubp_prog3 (B : ℕ) : Kit.XUBP (prog3 M R Q) B (time3 B) B :=
  Kit.xubp_prog (((Prog.ubp_prim0 _ rfl _).seq ((Prog.ubp_prim0 _ rfl _).seq
    ((Prog.ubp_prim0 _ rfl _).seq (Prog.ubp_prim0 _ rfl _)))).mono (by unfold time3; omega) le_rfl)

/-- The body of the loop: `prog1 ; M ; prog2 ; R ; prog3`. -/
noncomputable def bodyPTM :=
  (XProg.compile (prog1 M R Q)).seq ((machPhase M (eM M R Q)).seq
    ((XProg.compile (prog2 M R Q)).seq ((machPhase R (eR M R Q)).seq
      (XProg.compile (prog3 M R Q)))))

/-- The bound on the tapes at the start of a round, for state words at most `L` long and at most
`K` rounds. -/
def bB (L K : ℕ) : ℕ := L + K

/-- The time of the body. -/
def bodyTime (L K : ℕ) : ℕ :=
  Prog.unfrT (bB L K) + (machTime M + (time2 (bB L K + M.time) +
    (machTime R + time3 (2 * M.time + 1 + L + R.time + K))))

/-- The program of the machine `A` as a store program. -/
noncomputable def mrun (A : Machine) (w : List Bool) : ProbComp (List Bool) :=
  A.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) A.time w

/-- The store-level program of the body. -/
noncomputable def bodyF (s : Store (nT M R Q)) : ProbComp (Store (nT M R Q)) :=
  (prog1 M R Q).denote s >>= fun s =>
    ((fun w => Function.update s (eM M R Q (outW M)) w) <$> mrun M (s (eM M R Q (inW M)))) >>=
      fun s => (prog2 M R Q).denote s >>= fun s =>
        ((fun w => Function.update s (eR M R Q (outW R)) w) <$> mrun R (s (eR M R Q (inW R)))) >>=
          (prog3 M R Q).denote

/-- The stores at the start of a round. -/
def PreB (L K : ℕ) (s : Store (nT M R Q)) : Prop :=
  ∃ u rest j, s = cl M R Q (MultiTapeTM.frame u ++ rest) j ∧
    (MultiTapeTM.frame u ++ rest).length ≤ L ∧ j ≤ K

theorem len_cl (x : List Bool) (j : ℕ) (i : Fin (nT M R Q)) :
    (cl M R Q x j i).length ≤ x.length + j := by
  simp only [cl, Function.update_apply]
  split_ifs <;> simp

theorem len_S1 (rest u : List Bool) (j : ℕ) (i : Fin (nT M R Q)) :
    (S1 M R Q rest u j i).length ≤ rest.length + u.length + j := by
  simp only [S1, cl, Function.update_apply]
  split_ifs <;> (try simp) <;> omega

theorem len_S3 (rest w : List Bool) (j : ℕ) (i : Fin (nT M R Q)) :
    (S3 M R Q rest w j i).length ≤ (MultiTapeTM.frame w ++ rest).length + j := by
  simp only [S3, cl, Function.update_apply]
  split_ifs <;> (try simp) <;> omega

theorem len_update {k : ℕ} (s : Store k) (i : Fin k) (w : List Bool) (B : ℕ)
    (hs : ∀ t, (s t).length ≤ B) (hw : w.length ≤ B) :
    ∀ t, (Function.update s i w t).length ≤ B := by
  intro t
  by_cases h : t = i
  · subst h; simpa using hw
  · rw [Function.update_of_ne h]; exact hs t

theorem length_frame_append (u rest : List Bool) :
    (MultiTapeTM.frame u ++ rest).length = 2 * u.length + 1 + rest.length := by
  rw [List.length_append, Prog.length_frame]

/-- **The body is a phase on stores** from the stores at the start of a round. -/
theorem cruns_body (L K : ℕ) :
    CRuns (bodyPTM M R Q) (bodyTime M R L K) (PreB M R Q L K) (bodyF M R Q) := by
  -- the phases, with explicit preconditions
  have h3 := (cruns_prog_ubp (prog3 M R Q) (wf_prog3 M R Q)
    (xubp_prog3 M R Q (2 * M.time + 1 + L + R.time + K))).mono le_rfl
    (P' := fun s => ∃ rest w j y, s = Function.update (S3 M R Q rest w j) (eR M R Q (outW R)) y ∧
      (MultiTapeTM.frame w ++ rest).length ≤ 2 * M.time + 1 + L ∧ j ≤ K ∧ y.length ≤ R.time)
    (by
      rintro s ⟨rest, w, j, y, rfl, h1, h2, h3⟩
      refine len_update _ _ _ _ (fun t => (len_S3 M R Q rest w j t).trans (by omega)) (by omega))
  have hR := (cruns_mach R (eR M R Q)).mono le_rfl
    (P' := fun s => ∃ rest w j, s = S3 M R Q rest w j ∧
      (MultiTapeTM.frame w ++ rest).length ≤ 2 * M.time + 1 + L ∧ j ≤ K)
    (by rintro s ⟨rest, w, j, rfl, -, -⟩; exact S3_blank M R Q rest w j)
  have hR3 := hR.seq h3 (by
    rintro s ⟨rest, w, j, rfl, h1, h2⟩ a ha
    rw [ProbComp.eval_map] at ha
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    exact ⟨rest, w, j, y, rfl, h1, h2, length_le_time_of_mem_run R _ y hy⟩)
  have h2 := (cruns_prog_ubp (prog2 M R Q) (wf_prog2 M R Q)
    (xubp_prog2 M R Q (bB L K + M.time))).mono le_rfl
    (P' := fun s => ∃ u rest j w, s = Function.update (S1 M R Q rest u j) (eM M R Q (outW M)) w ∧
      (MultiTapeTM.frame u ++ rest).length ≤ L ∧ j ≤ K ∧ w.length ≤ M.time)
    (by
      rintro s ⟨u, rest, j, w, rfl, h1, h2, h3⟩
      rw [length_frame_append] at h1
      refine len_update _ _ _ _ (fun t => (len_S1 M R Q rest u j t).trans ?_) (by omega)
      unfold bB; omega)
  have h2R3 := h2.seq hR3 (by
    rintro s ⟨u, rest, j, w, rfl, h1, h2, h3⟩ a ha
    rw [denote_eq_run_flat_of_coinFree' (prog2 M R Q) (coinFree_prog2 M R Q), run_prog2] at ha
    rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    refine ⟨rest, w, j, rfl, ?_, h2⟩
    rw [length_frame_append] at h1 ⊢; omega)
  have hM := (cruns_mach M (eM M R Q)).mono le_rfl
    (P' := fun s => ∃ u rest j, s = S1 M R Q rest u j ∧
      (MultiTapeTM.frame u ++ rest).length ≤ L ∧ j ≤ K)
    (by rintro s ⟨u, rest, j, rfl, -, -⟩; exact S1_blank M R Q rest u j)
  have hM2R3 := hM.seq h2R3 (by
    rintro s ⟨u, rest, j, rfl, h1, h2⟩ a ha
    rw [ProbComp.eval_map] at ha
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    exact ⟨u, rest, j, w, rfl, h1, h2, length_le_time_of_mem_run M _ w hw⟩)
  have h1 := (cruns_prog_ubp (prog1 M R Q) (wf_prog1 M R Q) (xubp_prog1 M R Q (bB L K))).mono
    le_rfl (P' := PreB M R Q L K)
    (by
      rintro s ⟨u, rest, j, rfl, h1, h2⟩ t
      exact (len_cl M R Q _ j t).trans (by unfold bB; omega))
  have hall := h1.seq hM2R3 (by
    rintro s ⟨u, rest, j, rfl, h1, h2⟩ a ha
    rw [denote_eq_run_flat_of_coinFree' (prog1 M R Q) (coinFree_prog1 M R Q), run_prog1] at ha
    rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨u, rest, j, rfl, h1, h2⟩)
  exact hall

/-- **The law of one round** on a clean store with the state word `frame u ++ rest`. -/
theorem eval_bodyF (u rest : List Bool) (j : ℕ) :
    ProbComp.eval (bodyF M R Q (cl M R Q (MultiTapeTM.frame u ++ rest) j)) =
      (M.run u).bind fun w => (R.run (MultiTapeTM.frame w ++ rest)).map fun y => cl M R Q y (j - 1) := by
  simp only [bodyF, denote_eq_run_flat_of_coinFree' _ (coinFree_prog1 M R Q),
    denote_eq_run_flat_of_coinFree' _ (coinFree_prog2 M R Q),
    denote_eq_run_flat_of_coinFree' _ (coinFree_prog3 M R Q), run_prog1, pure_bind,
    bind_map_left, S1_in, run_prog2, S3_in, run_prog3]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, mrun, eval_machine_run]
  congr 1

end Body

/-! ### The loop machine -/

section Main

variable (M R Q : Machine)

open Foundations.Iterate

/-- The output tape of `Q`. -/
abbrev oQ : Fin (nT M R Q) := eQ M R Q (outW Q)

/-- The time of `prog0` from inputs at most `N` long. -/
def time0 (N K : ℕ) : ℕ := (K + 1) * (2 * (N + K) + 5)

/-- The time of `prog4` from tapes at most `B`. -/
def time4 (B : ℕ) : ℕ := 2 * (2 * (B + 1) + 3)

theorem xubp_prog0 (N K : ℕ) : Kit.XUBP (prog0 M R Q K) N (time0 N K) (N + K) := by
  intro ℓ hℓ
  have h := Prog.snocN_bounds (cnT M R Q) true (S := N + K) K ℓ (fun t => by have := hℓ t; omega)
    (by have := hℓ (cnT M R Q); omega)
  refine ⟨h.1, fun i => ?_⟩
  show Prog.lenBoundT _ ℓ i ≤ _
  rw [h.2, Function.update_apply]
  split_ifs
  · have := hℓ (cnT M R Q); omega
  · have := hℓ i; omega

theorem xubp_prog4 (B : ℕ) : Kit.XUBP (prog4 M R Q) B (time4 B) B :=
  Kit.xubp_prog (((Prog.ubp_prim0 _ rfl _).seq (Prog.ubp_prim0 _ rfl _)).mono
    (by unfold time4; omega) le_rfl)

/-- The phases after loading the input: the counter, the loop, `prog4`, `Q`. -/
noncomputable def mainPTM (K : ℕ) :=
  ((XProg.compile (prog0 M R Q K)).seq (loopPTM (cnT M R Q) (bodyPTM M R Q))).seq
    ((XProg.compile (prog4 M R Q)).seq (machPhase Q (eQ M R Q)))

/-- The time of the phases after loading the input. -/
def mainTime (N K : ℕ) : ℕ :=
  time0 N K + (K * (bodyTime M R (N + R.time) K + 1) + 2) + (time4 (N + R.time) + machTime Q)

/-- The store-level program of the phases after loading the input. -/
noncomputable def mainF (K : ℕ) (s : Store (nT M R Q)) : ProbComp (Store (nT M R Q)) :=
  ((prog0 M R Q K).denote s >>= fun s =>
      OracleComp.iterate (s (cnT M R Q)).length (bodyF M R Q) s) >>= fun s =>
    (prog4 M R Q).denote s >>= fun s =>
      (fun w => Function.update s (eQ M R Q (outW Q)) w) <$> mrun Q (s (eQ M R Q (inW Q)))

theorem length_le_of_mem_bind (u rest y : List Bool)
    (hy : y ∈ ((M.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)).support) :
    y.length ≤ R.time := by
  obtain ⟨w, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
  exact length_le_time_of_mem_run R _ y hy

variable {M R Q}
variable (step : List Bool → PMF (List Bool)) (Inv : ℕ → List Bool → Prop)
  (hround : ∀ j x, Inv (j + 1) x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧
    ((M.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)) = step x)
  (hinv : ∀ j x, Inv (j + 1) x → ∀ y ∈ (step x).support, Inv j y)

include hround hinv in
/-- **The law of the loop**: `K` rounds from the clean store of `x` are `K` steps of the kernel. -/
theorem eval_iterate_bodyF (L : ℕ) (hL : R.time ≤ L) :
    ∀ (K : ℕ) (x : List Bool), Inv K x → x.length ≤ L →
      ProbComp.eval (OracleComp.iterate K (bodyF M R Q) (cl M R Q x K)) =
        (kpow step K x).map fun y => cl M R Q y 0
  | 0, x, _, _ => by simp [kpow]
  | K + 1, x, hx, hxL => by
    obtain ⟨u, rest, rfl, hs⟩ := hround K x hx
    rw [OracleComp.iterate_succ_bind, ProbComp.eval_bind, eval_bodyF]
    simp only [kpow]
    rw [← hs]
    simp only [PMF.bind_bind, PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    rw [PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    have hyS : y ∈ (step (MultiTapeTM.frame u ++ rest)).support := by
      rw [← hs]; exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨w, hw, hy⟩
    simp only [Function.comp_apply, Nat.add_sub_cancel]
    exact eval_iterate_bodyF L hL K y (hinv _ _ hx y hyS)
      ((length_le_time_of_mem_run R _ y hy).trans hL)

include hround hinv in
/-- **The phases after loading the input are a phase on stores.** -/
theorem cruns_main (N K : ℕ) :
    CRuns (mainPTM M R Q K) (mainTime M R Q N K)
      (fun s => ∃ x, s = inputStore (stT M R Q) x ∧ Inv K x ∧ x.length ≤ N) (mainF M R Q K) := by
  set L := N + R.time
  have hb := (cruns_body M R Q L K).mono le_rfl
    (P' := fun s => (∃ x j, s = cl M R Q x j ∧ Inv j x ∧ x.length ≤ L ∧ j ≤ K) ∧
      s (cnT M R Q) ≠ [])
    (by
      rintro s ⟨⟨x, j, rfl, hx, hxL, hj⟩, hne⟩
      rw [cl_cnt] at hne
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by
        rcases j with _ | j
        · exact absurd rfl hne
        · omega⟩
      obtain ⟨u, rest, rfl, -⟩ := hround j x hx
      exact ⟨u, rest, j + 1, rfl, hxL, hj⟩)
  have hloop := hb.loop (cnT M R Q) (by
    rintro s ⟨x, j, rfl, hx, hxL, hj⟩ hne s' hs'
    rw [cl_cnt] at hne
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by
      rcases j with _ | j
      · exact absurd rfl hne
      · omega⟩
    obtain ⟨u, rest, rfl, hs⟩ := hround j x hx
    rw [eval_bodyF, PMF.mem_support_bind_iff] at hs'
    obtain ⟨w, hw, hs'⟩ := hs'
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
    have hyS : y ∈ (step (MultiTapeTM.frame u ++ rest)).support := by
      rw [← hs]; exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨w, hw, hy⟩
    refine ⟨⟨y, j, by simp, hinv _ _ hx y hyS,
      (length_le_time_of_mem_run R _ y hy).trans (by omega), by omega⟩, ?_⟩
    rw [cl_cnt, cl_cnt]; simp) K
  have h0 := (cruns_prog_ubp (prog0 M R Q K) (wf_prog0 M R Q K) (xubp_prog0 M R Q N K)).mono le_rfl
    (P' := fun s => ∃ x, s = inputStore (stT M R Q) x ∧ Inv K x ∧ x.length ≤ N)
    (by
      rintro s ⟨x, rfl, -, hxN⟩ t
      simp only [inputStore, Function.update_apply]
      split_ifs <;> simp [hxN])
  have h0l := h0.seq hloop (by
    rintro s ⟨x, rfl, hx, hxN⟩ a ha
    rw [denote_eq_run_flat_of_coinFree' _ (coinFree_prog0 M R Q K), run_prog0, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    refine ⟨⟨x, K, rfl, hx, by omega, le_rfl⟩, by rw [cl_cnt]; simp⟩)
  have hQ := (cruns_mach Q (eQ M R Q)).mono le_rfl
    (P' := fun s => ∃ y, s = S5 M R Q y) (by rintro s ⟨y, rfl⟩; exact S5_blank M R Q y)
  have h4 := (cruns_prog_ubp (prog4 M R Q) (wf_prog4 M R Q) (xubp_prog4 M R Q L)).mono le_rfl
    (P' := fun s => ∃ y, s = cl M R Q y 0 ∧ y.length ≤ L)
    (by rintro s ⟨y, rfl, hy⟩ t; exact (len_cl M R Q y 0 t).trans (by omega))
  have h4Q := h4.seq hQ (by
    rintro s ⟨y, rfl, -⟩ a ha
    rw [denote_eq_run_flat_of_coinFree' _ (coinFree_prog4 M R Q), run_prog4, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at ha
    exact ⟨y, ha⟩)
  have hall := h0l.seq h4Q (by
    rintro s ⟨x, rfl, hx, hxN⟩ a ha
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at ha
    obtain ⟨s1, hs1, ha⟩ := ha
    rw [denote_eq_run_flat_of_coinFree' _ (coinFree_prog0 M R Q K), run_prog0, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at hs1
    subst hs1
    rw [cl_cnt, List.length_replicate,
      eval_iterate_bodyF step Inv hround hinv L (by omega) K x hx (by omega)] at ha
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    refine ⟨y, rfl, ?_⟩
    -- the final state word is an output of `R` (or `x` itself when `K = 0`)
    clear h4Q h4 hQ h0l h0 hloop hb
    have hxL : x.length ≤ L := by omega
    clear hxN ha
    induction K generalizing x with
    | zero => simp [kpow] at hy; subst hy; omega
    | succ K ih =>
      obtain ⟨u, rest, rfl, hs⟩ := hround K x hx
      rw [kpow, PMF.mem_support_bind_iff] at hy
      obtain ⟨z, hz, hy⟩ := hy
      rw [← hs] at hz
      exact ih z (hinv _ _ hx z (by rw [← hs]; exact hz)) hy
        ((length_le_of_mem_bind M R u rest z hz).trans (by omega)))
  refine (hall.mono le_rfl fun s hs => hs).congr ?_
  · intro s _; rfl

include hround hinv in
/-- **The law of the phases after loading the input.** -/
theorem eval_mainF (N K : ℕ) (x : List Bool) (hx : Inv K x) (hxN : x.length ≤ N) :
    (ProbComp.eval (mainF M R Q K (inputStore (stT M R Q) x))).map (fun s => s (oQ M R Q)) =
      (kpow step K x).bind Q.run := by
  unfold mainF
  rw [denote_eq_run_flat_of_coinFree' _ (coinFree_prog0 M R Q K), run_prog0, pure_bind, cl_cnt,
    List.length_replicate, ProbComp.eval_bind,
    eval_iterate_bodyF step Inv hround hinv (N + R.time) (by omega) K x hx (by omega),
    PMF.bind_map, PMF.map_bind]
  congr 1
  funext y
  simp only [Function.comp_apply]
  rw [denote_eq_run_flat_of_coinFree' _ (coinFree_prog4 M R Q), run_prog4, pure_bind,
    ProbComp.eval_map, S5_in, mrun, eval_machine_run, PMF.map_comp]
  have : ((fun s => s (oQ M R Q)) ∘ fun w => Function.update (S5 M R Q y) (eQ M R Q (outW Q)) w) =
      id := by funext w; simp
  rw [this, PMF.map_id]

theorem len_oQ_of_mem (K : ℕ) (s a : Store (nT M R Q))
    (ha : a ∈ (ProbComp.eval (mainF M R Q K s)).support) : (a (oQ M R Q)).length ≤ Q.time := by
  unfold mainF at ha
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at ha
  obtain ⟨s1, -, ha⟩ := ha
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at ha
  obtain ⟨s2, -, ha⟩ := ha
  rw [ProbComp.eval_map] at ha
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  simp only [oQ, Function.update_self]
  exact length_le_time_of_mem_run Q _ w hw

variable (M R Q)

/-- The machine: load the input on the state tape, the main phases, emit the output of `Q`. -/
noncomputable def allPTM (K : ℕ) :=
  ((ofDeterministic (loadTM (stT M R Q))).seq (mainPTM M R Q K)).seq
    (ofDeterministic (emitTM (oQ M R Q)))

/-- **The clock of the loop machine** on inputs at most `N` long. -/
def loopTime (N K : ℕ) : ℕ := (2 * N + 2) + mainTime M R Q N K + (2 * Q.time + 2)

/-- **The loop machine** `loopMachine M R Q N K`: `K` rounds of "`M` on the first frame of the
state word, then `R` on `frame w ++ rest`", then `Q`, on inputs at most `N` long, re-entering one
copy of `M` and of `R` in every round. -/
noncomputable def loopMachine (N K : ℕ) : Machine :=
  Machine.ofPTM (allPTM M R Q K) (loopTime M R Q N K)

variable {M R Q}

include hround hinv in
/-- **The output law of the loop machine**: on `x` with `Inv x` and `|x| ≤ N`, `K` steps of the
kernel `step`, then `Q`. -/
theorem run_loopMachine (N K : ℕ) (x : List Bool) (hx : Inv K x) (hxN : x.length ≤ N) :
    (loopMachine M R Q N K).run x = (kpow step K x).bind Q.run := by
  have hload : (ofDeterministic (loadTM (stT M R Q)) :
      MultiTapePTM (nT M R Q) Bool Bool Empty).RunsWords x (fun _ => []) [] (2 * N + 2)
      (ProbOracleComp.sample (pure (inputStore (stT M R Q) x))) id (fun _ => []) :=
    (runsWords_of_runFrom (loadTM_runFrom (stT M R Q) x _ rfl [])).mono (by omega)
  have h₁ := RunsWords.seqStore hload (fun a ha => by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    exact cruns_main step Inv hround hinv N K x [] _ ⟨x, rfl, hx, hxN⟩)
  rw [pure_bind] at h₁
  have h₂ := h₁.seq_bind (t₂ := 2 * Q.time + 2) (prog₂ := fun a => pure a) (ws₂ := fun _ => id)
    (emit₂ := fun _ b => b (oQ M R Q)) (fun a b hab => by simpa using hab)
    (fun a _ _ _ _ ha => by
      have hlen := len_oQ_of_mem K _ a (mem_support_of_runWith_sample ha)
      refine (runsWords_of_runFrom_emit (e := fun b => b (oQ M R Q))
        (emitTM_runFrom (oQ M R Q) x a ([] ++ []))).mono ?_
      omega)
  have h₃ := h₂.of_map Prod.snd id (fun s => s (oQ M R Q))
  have heq : (Prod.snd <$> (ProbOracleComp.sample (mainF M R Q K (inputStore (stT M R Q) x)) >>=
      fun a => (fun b => (a, b)) <$>
        (pure a : ProbOracleComp (fun _ : Empty × List Bool => List Bool) _))) =
      ProbOracleComp.sample (mainF M R Q K (inputStore (stT M R Q) x)) := by
    simp
  rw [heq] at h₃
  rw [loopMachine, Machine.run_ofPTM]
  exact (Prog.eval_runClosed_of_runsWords h₃).trans
    (eval_mainF step Inv hround hinv N K x hx hxN)

end Main

/-! ### The cost of the loop machine -/

section Cost

variable (M R Q : Machine)

/-- The number of states of the body. -/
def bodyStates : ℕ :=
  (prog1 M R Q).size + (machStates M + ((prog2 M R Q).size + (machStates R + (prog3 M R Q).size)))

/-- **The number of states of the loop machine.** -/
def loopStates (K : ℕ) : ℕ :=
  2 + ((prog0 M R Q K).size + (1 + ((bodyStates M R Q + 1) + 1)) +
    ((prog4 M R Q).size + machStates Q)) + 2

theorem natCard_xprog {k : ℕ} (p : XProg k) : Nat.card p.State = p.size := by
  rw [Nat.card_eq_fintype_card, XProg.card_state]

theorem natCard_CS (A : Machine) : Nat.card (CS A) = 1 + A.states * (A.time + 1) := by
  rw [Nat.card_eq_fintype_card]
  simp [CS, Fintype.card_option, Fintype.card_prod]
  ring

theorem natCard_option' (α : Type) [Finite α] : Nat.card (Option α) = Nat.card α + 1 := by
  haveI := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

theorem states_loopMachine (N K : ℕ) : (loopMachine M R Q N K).states = loopStates M R Q K := by
  show Nat.card _ = _
  have h2 : Nat.card MarkWorkState = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  have h3 : Nat.card RewindWorkState = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  have h4 : Nat.card RewindState = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  have h5 : Nat.card Unit = 1 := Nat.card_unique
  have h6 : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  simp only [Nat.card_sum, natCard_option', natCard_xprog, natCard_CS, natCard_clearListState,
    List.length_finRange, h2, h3, h4, h5, h6, Nat.card_prod, Nat.card_fin]
  unfold loopStates bodyStates machStates
  ring

theorem tapes_loopMachine (N K : ℕ) :
    (loopMachine M R Q N K).tapes = 2 * (M.tapes + R.tapes + Q.tapes) + 15 := by
  show nT M R Q = _
  unfold nT mTapes; ring

theorem time_loopMachine (N K : ℕ) : (loopMachine M R Q N K).time = loopTime M R Q N K := rfl

/-- **The cost of the loop machine**, exactly: its clock plus the description length of a machine
with `2 (M.tapes + R.tapes + Q.tapes) + 15` tapes and `loopStates M R Q K` states. -/
theorem cost_loopMachine (N K : ℕ) :
    (loopMachine M R Q N K).cost = loopTime M R Q N K +
      6 * loopStates M R Q K * 3 ^ (2 * (M.tapes + R.tapes + Q.tapes) + 15) * 3 ^ 0 *
        Machine.entryBits (2 * (M.tapes + R.tapes + Q.tapes) + 15) (loopStates M R Q K) 0 := by
  rw [Machine.cost, Machine.descLen, states_loopMachine, tapes_loopMachine, time_loopMachine]

theorem size_snocN {k : ℕ} (c : Fin k) (b : Bool) : ∀ K, (Prog.snocN c b K).size = 36 + 60 * K
  | 0 => rfl
  | K + 1 => by
    rw [Prog.snocN, Prog.size, size_snocN c b K]
    show 36 + 60 * K + (3 + 2 * 1) * 12 = _
    ring

theorem size_prog0 (K : ℕ) : (prog0 M R Q K).size = 36 + 60 * K := size_snocN _ _ K

theorem size_prog1 : (prog1 M R Q).size = Prog.unfrP.size := rfl
theorem size_prog2 : (prog2 M R Q).size = Prog.frP.size + 2 * appP.size + 3 * 36 := by
  show Prog.frP.size + (appP.size + (appP.size + (36 + (36 + 36)))) = _
  ring
theorem size_prog3 : (prog3 M R Q).size = 4 * 36 := by
  simp [prog3, XProg.size, Prog.size, Prim.pad]
theorem size_prog4 : (prog4 M R Q).size = 2 * 36 := by
  simp [prog4, XProg.size, Prog.size, Prim.pad]

theorem unfrP_size_le : Prog.unfrP.size ≤ 1000 := by decide
theorem frP_size_le : Prog.frP.size ≤ 1000 := by decide
theorem appP_size_le : appP.size ≤ 400 := Prog.size_appT_le _ _ _ _

/-- **The number of states**: at most `60 K + machStates M + machStates R + machStates Q + 4000`,
with `machStates A ≤ 20 · cost A ^ 2` (`machStates_le`). -/
theorem loopStates_le (K : ℕ) :
    loopStates M R Q K ≤ 60 * K + machStates M + machStates R + machStates Q + 4000 := by
  unfold loopStates bodyStates
  rw [size_prog0, size_prog1, size_prog2, size_prog3, size_prog4]
  have := unfrP_size_le; have := frP_size_le; have := appP_size_le
  omega

theorem machTime_eq (A : Machine) : machTime A = A.tapes * (5 * A.time + 5) + 3 * A.time + 11 := by
  unfold machTime tidyTime cleanTime; ring

theorem machTime_le (A : Machine) : machTime A ≤ (5 * A.tapes + 8) * (A.time + 1) + 10 := by
  rw [machTime_eq]; nlinarith

theorem unfrT_eq (B : ℕ) : Prog.unfrT B = 20 * B ^ 2 + 40 * B + 12 := by
  unfold Prog.unfrT; ring

theorem time2_le (B : ℕ) : time2 B ≤ 1500 * (B + 1) ^ 2 := by
  unfold time2 Prog.frT appTime; nlinarith

/-- The size parameter of the clock: the input bound, the number of rounds and the clocks of
`M`, `R` and `Q`. -/
def dPar (N K : ℕ) : ℕ := N + K + M.time + R.time + Q.time + 1

/-- **The clock is linear in the number of rounds and in the clocks of the phases**, up to the
quadratic cost of the tape programs:
`loopTime ≤ K · (machTime M + machTime R + 7000 D²) + machTime Q + 100 D²`,
`D = N + K + M.time + R.time + Q.time + 1`. -/
theorem loopTime_le (N K : ℕ) :
    loopTime M R Q N K ≤
      K * (machTime M + machTime R + 7000 * dPar M R Q N K ^ 2) + machTime Q +
        100 * dPar M R Q N K ^ 2 := by
  set D := dPar M R Q N K with hD
  have hB1 : bB (N + R.time) K ≤ D := by unfold bB; rw [hD, dPar]; omega
  have hB2 : bB (N + R.time) K + M.time ≤ D := by unfold bB; rw [hD, dPar]; omega
  have hu : Prog.unfrT (bB (N + R.time) K) ≤ 72 * D ^ 2 := by
    rw [unfrT_eq]; have : 1 ≤ D := by rw [hD, dPar]; omega
    nlinarith
  have h2 : time2 (bB (N + R.time) K + M.time) ≤ 1500 * (D + 1) ^ 2 :=
    (time2_le _).trans (by gcongr)
  have h2' : 1500 * (D + 1) ^ 2 ≤ 6000 * D ^ 2 := by
    have : 1 ≤ D := by rw [hD, dPar]; omega
    nlinarith
  have h3 : time3 (2 * M.time + 1 + (N + R.time) + R.time + K) ≤ 40 * D ^ 2 := by
    unfold time3; have : 1 ≤ D := by rw [hD, dPar]; omega
    have : 2 * M.time + 1 + (N + R.time) + R.time + K ≤ 2 * D := by rw [hD, dPar]; omega
    nlinarith
  have hb : bodyTime M R (N + R.time) K + 1 ≤ machTime M + machTime R + 7000 * D ^ 2 := by
    have : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (by rw [hD, dPar]; omega)
    unfold bodyTime; omega
  have h0 : time0 N K ≤ 7 * D ^ 2 := by
    unfold time0; have : 1 ≤ D := by rw [hD, dPar]; omega
    have : K + 1 ≤ D := by rw [hD, dPar]; omega
    have : N + K ≤ D := by rw [hD, dPar]; omega
    nlinarith
  have h4 : time4 (N + R.time) ≤ 10 * D := by unfold time4; rw [hD, dPar]; omega
  have hd : 1 ≤ D := by rw [hD, dPar]; omega
  have hdd : D ≤ D ^ 2 := by nlinarith
  have hN : 2 * N + 2 + (2 * Q.time + 2) ≤ 6 * D := by rw [hD, dPar]; omega
  have hK : K * (bodyTime M R (N + R.time) K + 1) ≤
      K * (machTime M + machTime R + 7000 * D ^ 2) := Nat.mul_le_mul_left _ hb
  unfold loopTime mainTime
  omega

theorem three_pow_tapes_le (A : Machine) : 3 ^ A.tapes ≤ A.descLen := by
  unfold Machine.descLen Machine.entryBits
  have hs : 1 ≤ A.states := Fin.pos A.machine.initial
  have : 1 ≤ 6 * A.states * 3 ^ (0 : ℕ) * (4 + 4 * A.tapes + 4 * 0 + Nat.size 0 + A.states.size) := by
    have : 1 ≤ 4 + 4 * A.tapes + 4 * 0 + Nat.size 0 + A.states.size := by omega
    have : 1 ≤ 6 * A.states := by omega
    simp only [pow_zero, mul_one]; nlinarith
  calc 3 ^ A.tapes = 3 ^ A.tapes * 1 := by ring
    _ ≤ 3 ^ A.tapes * (6 * A.states * 3 ^ (0 : ℕ) *
        (4 + 4 * A.tapes + 4 * 0 + Nat.size 0 + A.states.size)) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

theorem size_le_self (S : ℕ) : Nat.size S ≤ S := Nat.size_le.mpr Nat.lt_two_pow_self

theorem entryBits_le (k S : ℕ) : Machine.entryBits k S 0 ≤ 4 + 4 * k + S := by
  unfold Machine.entryBits
  have := size_le_self S
  simp
  omega

/-- **The cost of the loop machine is polynomial**: with `S = loopStates M R Q K`
(`≤ 60 K + machStates M + machStates R + machStates Q + 4000`, `loopStates_le`) and
`k = M.tapes + R.tapes + Q.tapes`,
`cost ≤ loopTime + 6 · S · 3^15 · (descLen M · descLen R · descLen Q)² · (64 + 8 k + S)`;
the clock is bounded by `loopTime_le`. Nothing is exponential in the number of rounds `K`. -/
theorem cost_loopMachine_le (N K : ℕ) :
    (loopMachine M R Q N K).cost ≤ loopTime M R Q N K +
      6 * loopStates M R Q K * 3 ^ 15 * (M.descLen * R.descLen * Q.descLen) ^ 2 *
        (64 + 8 * (M.tapes + R.tapes + Q.tapes) + loopStates M R Q K) := by
  rw [cost_loopMachine]
  have h1 : 3 ^ (2 * (M.tapes + R.tapes + Q.tapes) + 15) ≤
      3 ^ 15 * (M.descLen * R.descLen * Q.descLen) ^ 2 := by
    have := three_pow_tapes_le M; have := three_pow_tapes_le R; have := three_pow_tapes_le Q
    calc 3 ^ (2 * (M.tapes + R.tapes + Q.tapes) + 15) =
        3 ^ 15 * (3 ^ M.tapes * 3 ^ R.tapes * 3 ^ Q.tapes) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h2 := entryBits_le (2 * (M.tapes + R.tapes + Q.tapes) + 15) (loopStates M R Q K)
  simp only [pow_zero, mul_one]
  have h3 : Machine.entryBits (2 * (M.tapes + R.tapes + Q.tapes) + 15) (loopStates M R Q K) 0 ≤
      64 + 8 * (M.tapes + R.tapes + Q.tapes) + loopStates M R Q K := by omega
  refine Nat.add_le_add_left ?_ _
  calc 6 * loopStates M R Q K * 3 ^ (2 * (M.tapes + R.tapes + Q.tapes) + 15) *
        Machine.entryBits (2 * (M.tapes + R.tapes + Q.tapes) + 15) (loopStates M R Q K) 0
      ≤ 6 * loopStates M R Q K * (3 ^ 15 * (M.descLen * R.descLen * Q.descLen) ^ 2) *
          (64 + 8 * (M.tapes + R.tapes + Q.tapes) + loopStates M R Q K) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h3
    _ = _ := by ring

/-- **A drop-in replacement for `Iterate.iterate`**: under the hypotheses of
`Iterate.run_iterate_of`, the loop machine has the output law of the unrolled `K` rounds, on the
inputs at most `N` long. -/
theorem run_loopMachine_eq_iterate (n N K : ℕ) (step : List Bool → PMF (List Bool))
    (Inv : List Bool → Prop)
    (hround : ∀ x, Inv x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧ x.length ≤ n ∧
      ((M.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)) = step x)
    (hinv : ∀ x, Inv x → ∀ y ∈ (step x).support, Inv y) (x : List Bool) (hx : Inv x)
    (hxN : x.length ≤ N) :
    (loopMachine M R Q N K).run x = (Iterate.iterate M R Q n K).run x := by
  have hr : ∀ (j : ℕ) x, (fun (_ : ℕ) x => Inv x) (j + 1) x → ∃ u rest,
      x = MultiTapeTM.frame u ++ rest ∧
      ((M.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)) = step x := by
    intro _ x hx
    obtain ⟨u, rest, h1, -, h3⟩ := hround x hx
    exact ⟨u, rest, h1, h3⟩
  rw [run_loopMachine step (fun _ x => Inv x) hr (fun _ x hx => hinv x hx) N K x hx hxN,
    Iterate.run_iterate_of M R Q n step Inv hround hinv K x hx]

end Cost

/-! ### Determinism -/

section Det

theorem coinIndep_csPTM (A : Machine) (hA : A.Deterministic) : CoinIndep (csPTM A) := by
  intro q a w o
  rcases q with _ | ⟨q, n⟩
  · rfl
  · simp only [csPTM, csTr]
    split_ifs
    · rw [hA q a _ Fin.elim0]
    · rfl

theorem coinIndep_machPhase (A : Machine) (hA : A.Deterministic) {n : ℕ}
    (e : Fin (mTapes A) ↪ Fin n) : CoinIndep (machPhase A e) :=
  (((coinIndep_csPTM A hA).seq (coinIndep_ofDeterministic _)).onWords true).extendTapes e

variable (M R Q : Machine)

/-- **The loop machine of deterministic machines is deterministic.** -/
theorem deterministic_loopMachine (hM : M.Deterministic) (hR : R.Deterministic)
    (hQ : Q.Deterministic) (N K : ℕ) : (loopMachine M R Q N K).Deterministic := by
  have hb : CoinIndep (bodyPTM M R Q) :=
    (XProg.coinIndep_compile _ (coinFree_prog1 M R Q)).seq ((coinIndep_machPhase M hM _).seq
      ((XProg.coinIndep_compile _ (coinFree_prog2 M R Q)).seq ((coinIndep_machPhase R hR _).seq
        (XProg.coinIndep_compile _ (coinFree_prog3 M R Q)))))
  have hm : CoinIndep (mainPTM M R Q K) :=
    ((XProg.coinIndep_compile _ (coinFree_prog0 M R Q K)).seq
      (CoinIndep.branch _ (CoinIndep.repeatUntilBlank _ hb) (coinIndep_ofDeterministic _))).seq
      ((XProg.coinIndep_compile _ (coinFree_prog4 M R Q)).seq (coinIndep_machPhase Q hQ _))
  exact deterministic_ofPTM (((coinIndep_ofDeterministic _).seq hm).seq
    (coinIndep_ofDeterministic _)) _

end Det

/-! ### A bound of degree six in the cost of the iterated machine -/

section Pow

variable (M R Q : Machine)

theorem tapes_le_cost (A : Machine) : A.tapes ≤ A.cost := by
  have h1 := three_pow_tapes_le A
  have h2 : A.tapes < 3 ^ A.tapes := Nat.lt_pow_self (by norm_num)
  unfold Machine.cost; omega

theorem descLen_le_cost (A : Machine) : A.descLen ≤ A.cost := by unfold Machine.cost; omega

theorem time_le_cost (A : Machine) : A.time ≤ A.cost := by unfold Machine.cost; omega

/-- The constant of the clock bound, from `R`, `Q`, `N`, `K`. -/
def tC (N K : ℕ) : ℕ :=
  K * (36 + machTime R + 7000 * (1 + (N + K + R.time + Q.time + 1)) ^ 2) + machTime Q +
    100 * (1 + (N + K + R.time + Q.time + 1)) ^ 2

/-- The constant of the description bound, from `R`, `Q`, `K`. -/
def sC (K : ℕ) : ℕ := 60 * K + machStates R + machStates Q + 4000

/-- **The constant of the cost bound**: depends on `R`, `Q`, `N`, `K` only. -/
def loopC (N K : ℕ) : ℕ :=
  tC R Q N K + 6 * (20 + sC R Q K) * 3 ^ 15 * (R.descLen * Q.descLen) ^ 2 *
    (92 + 8 * R.tapes + 8 * Q.tapes + sC R Q K)

/-- **The cost of the loop machine is at most `loopC R Q N K · cost(M)^6`**: polynomial of a fixed
degree in the cost of the iterated machine `M`, whatever the number of rounds `K`. -/
theorem cost_loopMachine_le_pow (N K : ℕ) :
    (loopMachine M R Q N K).cost ≤ loopC R Q N K * M.cost ^ 6 := by
  set c := M.cost with hc
  have c1 : 1 ≤ c := M.one_le_cost
  have hk : M.tapes ≤ c := tapes_le_cost M
  have ht : M.time ≤ c := time_le_cost M
  have hd : M.descLen ≤ c := descLen_le_cost M
  have hms : machStates M ≤ 20 * c ^ 2 := machStates_le M
  have hc2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ c1
  -- the states
  have hS : loopStates M R Q K ≤ (20 + sC R Q K) * c ^ 2 := by
    have := loopStates_le M R Q K
    unfold sC
    nlinarith
  -- the clock
  set D0 := N + K + R.time + Q.time + 1
  have hD : dPar M R Q N K ≤ (1 + D0) * c := by
    have : D0 ≤ D0 * c := Nat.le_mul_of_pos_right _ c1
    have e : (1 + D0) * c = c + D0 * c := by ring
    rw [e]; unfold dPar; omega
  have hD2 : dPar M R Q N K ^ 2 ≤ (1 + D0) ^ 2 * c ^ 2 := by
    calc dPar M R Q N K ^ 2 ≤ ((1 + D0) * c) ^ 2 := Nat.pow_le_pow_left hD 2
      _ = _ := by ring
  have hmt : machTime M ≤ 36 * c ^ 2 := by
    have := machTime_le M
    have : (5 * M.tapes + 8) * (M.time + 1) ≤ (5 * c + 8) * (c + 1) := by gcongr
    nlinarith
  have hT : loopTime M R Q N K ≤ tC R Q N K * c ^ 2 := by
    have h := loopTime_le M R Q N K
    unfold tC
    have e1 : K * (machTime M + machTime R + 7000 * dPar M R Q N K ^ 2) ≤
        K * ((36 + machTime R + 7000 * (1 + D0) ^ 2) * c ^ 2) := by
      apply Nat.mul_le_mul_left
      nlinarith
    have e2 : machTime Q + 100 * dPar M R Q N K ^ 2 ≤
        (machTime Q + 100 * (1 + D0) ^ 2) * c ^ 2 := by nlinarith
    calc loopTime M R Q N K ≤ _ := h
      _ ≤ K * ((36 + machTime R + 7000 * (1 + D0) ^ 2) * c ^ 2) +
          (machTime Q + 100 * (1 + D0) ^ 2) * c ^ 2 := by omega
      _ = _ := by ring
  -- the description
  have hE : 64 + 8 * (M.tapes + R.tapes + Q.tapes) + loopStates M R Q K ≤
      (92 + 8 * R.tapes + 8 * Q.tapes + sC R Q K) * c ^ 2 := by
    have : M.tapes ≤ c ^ 2 := hk.trans (by nlinarith)
    nlinarith
  have hDL : (M.descLen * R.descLen * Q.descLen) ^ 2 ≤ (R.descLen * Q.descLen) ^ 2 * c ^ 2 := by
    calc (M.descLen * R.descLen * Q.descLen) ^ 2 = M.descLen ^ 2 * (R.descLen * Q.descLen) ^ 2 := by
          ring
      _ ≤ c ^ 2 * (R.descLen * Q.descLen) ^ 2 := by gcongr
      _ = _ := by ring
  have hcost := cost_loopMachine_le M R Q N K
  have hdesc : 6 * loopStates M R Q K * 3 ^ 15 * (M.descLen * R.descLen * Q.descLen) ^ 2 *
      (64 + 8 * (M.tapes + R.tapes + Q.tapes) + loopStates M R Q K) ≤
      6 * ((20 + sC R Q K) * c ^ 2) * 3 ^ 15 * ((R.descLen * Q.descLen) ^ 2 * c ^ 2) *
        ((92 + 8 * R.tapes + 8 * Q.tapes + sC R Q K) * c ^ 2) := by gcongr
  have hc6 : c ^ 2 ≤ c ^ 6 := Nat.pow_le_pow_right c1 (by norm_num)
  calc (loopMachine M R Q N K).cost
      ≤ tC R Q N K * c ^ 2 + 6 * ((20 + sC R Q K) * c ^ 2) * 3 ^ 15 *
          ((R.descLen * Q.descLen) ^ 2 * c ^ 2) *
          ((92 + 8 * R.tapes + 8 * Q.tapes + sC R Q K) * c ^ 2) := by omega
    _ ≤ tC R Q N K * c ^ 6 + 6 * (20 + sC R Q K) * 3 ^ 15 * (R.descLen * Q.descLen) ^ 2 *
          (92 + 8 * R.tapes + 8 * Q.tapes + sC R Q K) * c ^ 6 := by
        have : c ^ 2 * c ^ 2 * c ^ 2 = c ^ 6 := by ring
        have e : 6 * ((20 + sC R Q K) * c ^ 2) * 3 ^ 15 * ((R.descLen * Q.descLen) ^ 2 * c ^ 2) *
            ((92 + 8 * R.tapes + 8 * Q.tapes + sC R Q K) * c ^ 2) =
            6 * (20 + sC R Q K) * 3 ^ 15 * (R.descLen * Q.descLen) ^ 2 *
              (92 + 8 * R.tapes + 8 * Q.tapes + sC R Q K) * c ^ 6 := by ring
        rw [e]
        have := Nat.mul_le_mul_left (tC R Q N K) hc6
        omega
    _ = loopC R Q N K * c ^ 6 := by unfold loopC; ring

end Pow

end Foundations.MLoop
