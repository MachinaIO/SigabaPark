import Definitions.Def_Foundations_MachineRoutine
import Definitions.Def_Foundations_Iterate
import Definitions.Def_Foundations_MachineKit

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

end Foundations.MLoop
