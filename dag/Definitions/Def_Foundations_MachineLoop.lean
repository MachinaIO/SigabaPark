import Definitions.Def_Foundations_MachineRoutine
import Definitions.Def_Foundations_Iterate
import Definitions.Def_Foundations_MachineKit
import SigabaNeoStd.Machines.Prog.AppendWCost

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
    {I : Store n → Prop} {F : Store n → ProbComp (Store n)} (h : CRuns m t I F)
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
      (fun j _ u hu => h x o u hu.1) (fun u hu => h x o u hu.1)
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
def tX (i : Fin 6) : Fin (nT M R Q) := ⟨mTapes M + mTapes R + mTapes Q + i, by omega⟩

/-- The tapes of the phase of `M`. -/
def eM : Fin (mTapes M) ↪ Fin (nT M R Q) :=
  ⟨fun j => ⟨j, by omega⟩, fun i j h => by simpa [Fin.ext_iff] using h⟩

/-- The tapes of the phase of `R`. -/
def eR : Fin (mTapes R) ↪ Fin (nT M R Q) :=
  ⟨fun j => ⟨mTapes M + j, by omega⟩, fun i j h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

/-- The tapes of the phase of `Q`. -/
def eQ : Fin (mTapes Q) ↪ Fin (nT M R Q) :=
  ⟨fun j => ⟨mTapes M + mTapes R + j, by omega⟩, fun i j h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

theorem val_inW (A : Machine) : (inW A).val = 2 * A.tapes + 1 := by
  simp [inW]; omega

theorem val_outW (A : Machine) : (outW A).val = 2 * A.tapes := by
  simp [outW]; omega

theorem val_tX (i : Fin 6) : (tX M R Q i).val = mTapes M + mTapes R + mTapes Q + i := rfl
theorem val_eM (j : Fin (mTapes M)) : (eM M R Q j).val = j := rfl
theorem val_eR (j : Fin (mTapes R)) : (eR M R Q j).val = mTapes M + j := rfl
theorem val_eQ (j : Fin (mTapes Q)) : (eQ M R Q j).val = mTapes M + mTapes R + j := rfl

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
      simp_all [Fin.ext_iff, val_tX, val_eM, val_inW] <;> omega⟩

/-- Framing the output of `M`. -/
def u2 : Fin 3 ↪ Fin (nT M R Q) :=
  ⟨![eM M R Q (outW M), tX M R Q 2, tX M R Q 3], by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.ext_iff, val_tX, val_eM, val_outW] <;> omega⟩

/-- Appending the framed output of `M` to the input of `R`. -/
def u3 : Fin 4 ↪ Fin (nT M R Q) :=
  ⟨![eR M R Q (inW R), eM M R Q (outW M), tX M R Q 4, tX M R Q 5], by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.ext_iff, val_tX, val_eM, val_eR, val_outW, val_inW] <;> omega⟩

/-- Appending the rest of the state word to the input of `R`. -/
def u4 : Fin 4 ↪ Fin (nT M R Q) :=
  ⟨![eR M R Q (inW R), stT M R Q, tX M R Q 4, tX M R Q 5], by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.ext_iff, val_tX, val_eR, val_inW] <;> omega⟩

/-- **Before `M`**: move the first frame of the state word to the input of `M`. -/
def prog1 : XProg (nT M R Q) := .frame (u1 M R Q) (.prog Prog.unfrP)

/-- **Between `M` and `R`**: the input of `R` is `frame w ++ rest`; clear the other tapes. -/
def prog2 : XProg (nT M R Q) :=
  .seq (.frame (u2 M R Q) (.prog Prog.frP)) <|
  .seq (.frame (u3 M R Q) (.prog appP)) <|
  .seq (.frame (u4 M R Q) (.prog appP)) <|
  .prog (.prim (.clear (stT M R Q)) ⨾ .prim (.clear (eM M R Q (outW M))) ⨾
    .prim (.clear (eM M R Q (inW M))))

/-- **After `R`**: its output is the new state word; drop one bit of the counter. -/
def prog3 : XProg (nT M R Q) :=
  .prog (.prim (.copy (stT M R Q) (eR M R Q (outW R))) ⨾ .prim (.clear (eR M R Q (outW R))) ⨾
    .prim (.clear (eR M R Q (inW R))) ⨾ .prim (.tail (cnT M R Q)))

/-- **Setup**: write `K` ones on the counter. -/
def prog0 (K : ℕ) : XProg (nT M R Q) := .prog (Prog.snocN (cnT M R Q) true K)

/-- **After the loop**: move the state word to the input of `Q`. -/
def prog4 : XProg (nT M R Q) :=
  .prog (.prim (.copy (eQ M R Q (inW Q)) (stT M R Q)) ⨾ .prim (.clear (stT M R Q)))

end Layout

end Foundations.MLoop
