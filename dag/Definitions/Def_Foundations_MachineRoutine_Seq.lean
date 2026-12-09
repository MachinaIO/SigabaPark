import Definitions.Def_Foundations_MachineRoutine
import SigabaNeoStd.Machines.Prog.FrameSize

/-!
# Sequential handler routines: program ; machine ; program, and program ; query ; program

Two ready-made compositions of the phases of `Def_Foundations_MachineRoutine`, with their laws as
plain distributions:

* **`runsIn_seq3`** (closed routines, for `Routine`/`RunsIn`): a compiled framed program `p₁`, then
  an arbitrary closed machine `M` run by `machPhase M e` on the word of tape `e (inW M)`, then a
  compiled program `p₃` on the store with `M`'s output on tape `e (outW M)`. Law
  `law p₁ s >>= fun s₁ => M.run (s₁ (e (inW M))) >>= fun w => law p₃ (update s₁ (e (outW M)) w)`,
  halting bound `timeBoundT p₁ ℓ₁ + machTime M + timeBoundT p₃ ℓ₃`.
* **`fwdRuns_seq_query`** (forwarding routines, for `Relay.FwdRoutine`/`FwdRuns`): a program `p₁`
  (run with the host's channels untouched), **one query** `Q s₁` to the host's channel `op` (its
  answer cut to `lim` bits, written on tape `e tOut`), then a program `p₃`. Joint law of the final
  store and the host's state, from the host state `u`:
  `law p₁ s >>= fun s₁ => O' (op, Q s₁) u >>= fun r => (law p₃ (update s₁ (e tOut) (r.1.take lim))).map (·, r.2)`.

Both are instances of `SRuns.seq` and the bridges `runsIn_of_sruns`, `fwdRuns_of_sruns`; other
shapes (several machine phases, branches) are composed the same way.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MRoutine

open SigabaNeo Cslib Turing MultiTapeMachine MultiTapeTM Foundations.TidyRun

/-! ### Laws of programs against the closed oracle -/

theorem runWith_noO_bind {α β : Type}
    (F : ProbOracleComp (fun _ : Empty × List Bool => List Bool) α)
    (G : α → ProbOracleComp (fun _ : Empty × List Bool => List Bool) β) :
    (ProbOracleComp.runWith noO (F >>= G) ()).map Prod.fst =
      ((ProbOracleComp.runWith noO F ()).map Prod.fst).bind
        fun a => (ProbOracleComp.runWith noO (G a) ()).map Prod.fst := by
  rw [ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_map]
  rfl

theorem runWith_noO_sample {α : Type} (d : ProbComp α) :
    (ProbOracleComp.runWith noO (ProbOracleComp.sample (spec :=
      fun _ : Empty × List Bool => List Bool) d) ()).map Prod.fst = ProbComp.eval d := by
  rw [ProbOracleComp.runWith_sample, PMF.map_comp]
  exact PMF.map_id _

/-- The results of a sequence are results of a continuation from a result of the first part. -/
theorem supp_bind {Op : Type} {α β : Type}
    {F : ProbOracleComp (fun _ : Op × List Bool => List Bool) α}
    {G : α → ProbOracleComp (fun _ : Op × List Bool => List Bool) β} {b : β}
    (h : Supp (F >>= G) b) : ∃ a, Supp F a ∧ Supp (G a) b := by
  obtain ⟨σ, O, u, u', h⟩ := h
  rw [ProbOracleComp.runWith_bind] at h
  obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  exact ⟨x.1, ⟨σ, O, u, x.2, hx⟩, ⟨σ, O, x.2, u', h⟩⟩

/-! ### Program ; machine ; program -/

section Seq3

variable {n : ℕ}

/-- The closed routine *program ; machine ; program*. -/
noncomputable def seq3 (p₁ : Tape.XProg n) (M : Machine) (e : Fin (mTapes M) ↪ Fin n)
    (p₃ : Tape.XProg n) (T : ℕ) : Routine n :=
  routineF (((Tape.XProg.compile p₁).seq (machPhase M e)).seq (Tape.XProg.compile p₃)) T

theorem states_seq3 (p₁ : Tape.XProg n) (M : Machine) (e : Fin (mTapes M) ↪ Fin n)
    (p₃ : Tape.XProg n) (T : ℕ) :
    (seq3 p₁ M e p₃ T).states = p₁.size + machStates M + p₃.size := by
  unfold seq3
  rw [states_routineF, Nat.card_sum, Nat.card_sum, natCard_machPhase, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Tape.XProg.card_state, Tape.XProg.card_state]

/-- **Program ; machine ; program**: from `s` (fitting `ℓ₁`), if `p₁` leaves the tapes of the
machine phase other than its input blank, and every store after the machine fits `ℓ₃`, the routine
halts within `timeBoundT p₁ ℓ₁ + machTime M + timeBoundT p₃ ℓ₃` steps with the law
`law p₁ s >>= fun s₁ => M.run (s₁ (e (inW M))) >>= fun w => law p₃ (update s₁ (e (outW M)) w)`. -/
theorem runsIn_seq3 (p₁ : Tape.XProg n) (hp₁ : p₁.WF) (ℓ₁ : Fin n → ℕ) (M : Machine)
    (e : Fin (mTapes M) ↪ Fin n) (p₃ : Tape.XProg n) (hp₃ : p₃.WF) (ℓ₃ : Fin n → ℕ) (T : ℕ)
    (s : Fin n → List Bool) (hs : Tape.Fits s ℓ₁)
    (hmid : ∀ s₁ ∈ (Tape.XProg.law p₁ s).support, ∀ j, j ≠ inW M → s₁ (e j) = [])
    (hend : ∀ s₁ ∈ (Tape.XProg.law p₁ s).support, ∀ w ∈ (M.run (s₁ (e (inW M)))).support,
      Tape.Fits (Function.update s₁ (e (outW M)) w) ℓ₃) :
    (seq3 p₁ M e p₃ T).RunsIn
      (Tape.XProg.timeBoundT p₁ ℓ₁ + machTime M + Tape.XProg.timeBoundT p₃ ℓ₃) s
      ((Tape.XProg.law p₁ s).bind fun s₁ => (M.run (s₁ (e (inW M)))).bind
        fun w => Tape.XProg.law p₃ (Function.update s₁ (e (outW M)) w)) := by
  have h1 := (srunsProg p₁ hp₁ ℓ₁).mono le_rfl (P' := fun s' => s' = s) (fun s' h => h ▸ hs)
  have h2 := (srunsMach M e).mono le_rfl
    (P' := fun s₁ => s₁ ∈ (Tape.XProg.law p₁ s).support) (fun s₁ h => hmid s₁ h)
  have h12 := h1.seq h2 (fun s' hs' a ha => by subst hs'; exact supp_sample ha)
  have h123 := h12.seq (srunsProg p₃ hp₃ ℓ₃) (fun s' hs' a ha => by
    subst hs'
    obtain ⟨s₁, hs₁, ha⟩ := supp_bind ha
    have hs₁' : s₁ ∈ (Tape.XProg.law p₁ s').support := supp_sample hs₁
    have ha' := supp_sample ha
    rw [ProbComp.eval_map] at ha'
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha'
    exact hend s₁ hs₁' w hw)
  have := runsIn_of_sruns _ T _ h123 s rfl
  rw [runWith_noO_bind, runWith_noO_bind, runWith_noO_sample, PMF.bind_bind] at this
  unfold seq3
  convert this using 2
  · rfl
  · funext s₁
    rw [runWith_noO_sample, ProbComp.eval_map, PMF.bind_map]
    congr 1
    funext w
    exact (runWith_noO_sample _).symm

end Seq3

/-! ### Program ; query ; program -/

section SeqQ

variable {n ops' : ℕ}

/-- The forwarding routine *program ; query ; program*. -/
noncomputable def seqQ (p₁ : Tape.XProg n) (op : Fin ops') (e : Fin 3 ↪ Fin n) (p₃ : Tape.XProg n)
    (T : ℕ) : Relay.FwdRoutine n ops' :=
  fwdF (((liftOps (ops' := ops') (Tape.XProg.compile p₁)).seq (queryPhase op e)).seq
    (liftOps (ops' := ops') (Tape.XProg.compile p₃))) T

theorem states_seqQ (p₁ : Tape.XProg n) (op : Fin ops') (e : Fin 3 ↪ Fin n) (p₃ : Tape.XProg n)
    (T : ℕ) : Fintype.card (seqQ p₁ op e p₃ T).State = p₁.size + 12 + p₃.size := by
  unfold seqQ
  rw [states_fwdF, Nat.card_sum, Nat.card_sum, natCard_queryPhase, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Tape.XProg.card_state, Tape.XProg.card_state]

/-- **Program ; query ; program**: from `s` (fitting `ℓ₁`), if `p₁` writes `frame (Q s₁) ++ 1^lim`
(`|Q s₁| ≤ B`) on tape `e tIn` and leaves the tapes `e tOut`, `e 2` blank, and every store with an
answer of at most `lim` bits on tape `e tOut` fits `ℓ₃`, the forwarding routine realizes, against
every host oracle `O'` from every host state `u`, the joint law
`law p₁ s >>= fun s₁ => O' (op, Q s₁) u >>= fun r => (law p₃ (update s₁ (e tOut) (r.1.take lim))).map (·, r.2)`
within `timeBoundT p₁ ℓ₁ + queryTime B lim + timeBoundT p₃ ℓ₃` steps. -/
theorem fwdRuns_seq_query {τ : Type} (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))
    (p₁ : Tape.XProg n) (hp₁ : p₁.WF) (ℓ₁ : Fin n → ℕ) (op : Fin ops') (e : Fin 3 ↪ Fin n)
    (lim B : ℕ) (Q : (Fin n → List Bool) → List Bool) (p₃ : Tape.XProg n) (hp₃ : p₃.WF)
    (ℓ₃ : Fin n → ℕ) (s : Fin n → List Bool) (hs : Tape.Fits s ℓ₁)
    (hmid : ∀ s₁ ∈ (Tape.XProg.law p₁ s).support,
      s₁ (e tIn) = MultiTapeTM.frame (Q s₁) ++ List.replicate lim true ∧ (Q s₁).length ≤ B ∧
        s₁ (e tOut) = [] ∧ s₁ (e 2) = [])
    (hend : ∀ s₁ ∈ (Tape.XProg.law p₁ s).support, ∀ w : List Bool, w.length ≤ lim →
      Tape.Fits (Function.update s₁ (e tOut) w) ℓ₃) :
    Relay.FwdRuns O' (seqQ p₁ op e p₃
        (Tape.XProg.timeBoundT p₁ ℓ₁ + queryTime B lim + Tape.XProg.timeBoundT p₃ ℓ₃)) s
      fun u => (Tape.XProg.law p₁ s).bind fun s₁ => (O' (op, Q s₁) u).bind
        fun r => (Tape.XProg.law p₃ (Function.update s₁ (e tOut) (r.1.take lim))).map
          fun s₃ => (s₃, r.2) := by
  have h1 := (SRuns.lift (ops' := ops') (srunsProg p₁ hp₁ ℓ₁)).mono le_rfl
    (P' := fun s' => s' = s) (fun s' h => h ▸ hs)
  have h2 := (srunsQuery op e lim B Q).mono le_rfl
    (P' := fun s₁ => s₁ ∈ (Tape.XProg.law p₁ s).support) (fun s₁ h => hmid s₁ h)
  have h12 := h1.seq h2 (fun s' hs' a ha => by subst hs'; exact supp_sample ha)
  have h123 := h12.seq (SRuns.lift (ops' := ops') (srunsProg p₃ hp₃ ℓ₃)) (fun s' hs' a ha => by
    subst hs'
    obtain ⟨s₁, hs₁, ha⟩ := supp_bind ha
    have hs₁' : s₁ ∈ (Tape.XProg.law p₁ s').support := supp_sample hs₁
    obtain ⟨w, -, rfl⟩ := supp_map ha
    exact hend s₁ hs₁' _ (List.length_take_le _ _))
  have := fwdRuns_of_sruns O' _ _ h123 s rfl
  unfold seqQ
  convert this using 2 with u
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.bind_bind, PMF.bind_map]
  congr 1
  funext s₁
  simp only [Function.comp_apply, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map]
  congr 1
  funext r
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, ProbOracleComp.runWith_sample]
  rfl

end SeqQ

end Foundations.MRoutine
