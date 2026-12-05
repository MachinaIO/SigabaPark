import Definitions.Def_Foundations_ElGamal_FwdProgs

/-!
# The forwarding handler kit of the ElGamal cipher adversary

Boneh–Shoup (v0.6), Section 11.5.2, proof of Theorem 11.5: the cipher adversary `B_s` answers the
semantic-security adversary's queries through the joint oracle `ElGamalR.fwdOracle`. This file
builds the forwarding routines of `ElGamalR.FwdHandlerKit` with the generic routine kit
(`Def_Foundations_MachineRoutine`) and closes `Foundations.ElGamalR.fwdHandlerKit_exists`
(`fwdHandlerKit_exists'`).

## The routines (`Hf`, on `m + 3 = 30 + mTapes (machQ)` tapes)

* **Channel `1`** (`mc1`): write `w₀ = encodeTuple [pwK, g^0, 0^zLen]`; run the PreKDF machine
  `ElGamalP.machQ` on it twice (machine phase; each run draws `α ← expSampler q t` and outputs
  `frame (view g^α) ++ …`, `run_MQ`); `post1` answers `view g^α` and writes the state
  `encodeTuple [view g^α, g^β]` on a blank state, and otherwise answers the state's first
  component (the draws are then discarded). Law `law_ch1`.
* **Channel `0`** (`mc0`): the constant-time prefix phase copies `take (NQ + 1) q`
  (`NQ = 4 · max msgLens + 2`); `front0` tests validity (`cond0_spec`: exactly `ValidQ p q` and a
  two-component state) and writes `frame q ++ 1^lim` (`lim = TE e`); a branch on the validity flag
  runs the query phase (one host query on channel `0` with `q`, answer cut to `lim` bits) and
  `ans0`, or nothing. Law `law_ch0`, for host oracles whose answers have at most `TE e` bits.
* `sruns_mc0`, `sruns_mc1`: the routines as phases on stores; `runs_Hf`: `FwdRuns`.

## Cost

With `X = sizeX` and `G = (100 + KM) X^4` (`cost machQ ≤ KM X^4`): `3^m ≤ 3^30 G²`, states
`≤ 10^7 G²`, clocks `≤ 10^8 G²`, so the kit has the constants `c = 3^30 (100 + KM)^2`, `d = 8`.
The only table is that of the message lengths (`|msgLens|` entries of at most `max msgLens` bits).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.ElGamalFK

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine

/-! ### The front program and the validity of a query -/

section Valid

variable (n lim : ℕ) (lens : List ℕ)

theorem run_front0 (st C : List Bool) (tw : Bool) (hC : C.length ≤ n)
    (hst : (st = [] ∧ tw = false) ∨
      ∃ a rest, st = MultiTapeTM.frame a ++ rest ∧ a.length < n ∧ tw = decide (rest ≠ [])) :
    ∃ M₀ M₁ : List Bool, (∀ a a', C = MultiTapeTM.frame a ++ MultiTapeTM.frame a' →
        a.length < n → a'.length < n → M₀ = a ∧ M₁ = a') ∧
      Prog.run (front0 n lim lens) (in0 st C) = out0 lim st C (cond0 lens C M₀ M₁ tw) := by
  obtain ⟨X, M₀, M₁, h₀, h₁, hp⟩ := run_parse0 n st C
  refine ⟨M₀, M₁, fun a a' hC' ha ha' => ?_, ?_⟩
  · have h2 := run_parse0_pair n st a a' ha ha'
    rw [← hC', hp] at h2
    exact ⟨congrFun h2 5, congrFun h2 6⟩
  · rw [front0, Prog.run_seq, hp]
    exact run_rest0 n lim lens st C X M₀ M₁ tw h₀ h₁ hC hst

/-- The states' words. -/
theorem encF_cases (P : DLog.ZpParams) (p : PKE.Params) (s : ElGamalR.FSt)
    (hs : ElGamalR.InvF P p s) (hn : ElGamalR.NA P p < n) :
    (ElGamalR.encF s = [] ∧ two s = false) ∨
      ∃ a rest, ElGamalR.encF s = MultiTapeTM.frame a ++ rest ∧ a.length < n ∧
        two s = decide (rest ≠ []) := by
  rcases s with _ | ⟨a, _ | v⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have := (hs a none rfl).1
    exact Or.inr ⟨a, [], by simp [ElGamalR.encF, Prog.encodeTuple_single], by omega,
      by simp [two]⟩
  · have := (hs a (some v) rfl).1
    refine Or.inr ⟨a, MultiTapeTM.frame v, ?_, by omega, ?_⟩
    · simp [ElGamalR.encF, Prog.encodeTuple_cons, Prog.encodeTuple_single]; rfl
    · have : MultiTapeTM.frame v ≠ [] := by
        intro h; have := congrArg List.length h; simp [Prog.length_frame] at this
      simp [two, this]

end Valid

/-! ### Valid queries -/

section ValidQ

theorem decodeArgs_two (a a' : List Bool) : decodeArgs 2 (encodeTuple [a, a']) = some [a, a'] := by
  have h : ∃ xs : List (List Bool), xs.length = 2 ∧ encodeTuple xs = encodeTuple [a, a'] :=
    ⟨[a, a'], rfl, rfl⟩
  rw [decodeArgs, dif_pos h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)

theorem decodeArgs_eq_some {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : encodeTuple xs = w := by
  unfold decodeArgs at h
  split_ifs at h with hh
  cases h
  exact (Classical.choose_spec hh).2

theorem encodeTuple_two (a a' : List Bool) :
    encodeTuple [a, a'] = MultiTapeTM.frame a ++ MultiTapeTM.frame a' := by
  rw [Prog.encodeTuple_cons, Prog.encodeTuple_single]

/-- The longest message. -/
def maxL (p : PKE.Params) : ℕ := p.msgLens.sup id

/-- The bound on the valid queries. -/
def NQ (p : PKE.Params) : ℕ := 4 * maxL p + 2

/-- The message lengths as a list. -/
noncomputable def lensL (p : PKE.Params) : List ℕ := p.msgLens.sort (· ≤ ·)

/-- A valid challenge query. -/
def ValidQ (p : PKE.Params) (q : List Bool) : Prop :=
  ∃ m₀ m₁, decodeArgs 2 q = some [m₀, m₁] ∧ PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧
    m₀.length = m₁.length

theorem le_maxL (p : PKE.Params) {l : ℕ} (h : l ∈ p.msgLens) : l ≤ maxL p :=
  Finset.le_sup (f := id) h

theorem mem_lensL (p : PKE.Params) (l : ℕ) : l ∈ lensL p ↔ l ∈ p.msgLens := by
  simp [lensL]

theorem validQ_length (p : PKE.Params) {q : List Bool} (h : ValidQ p q) : q.length ≤ NQ p := by
  obtain ⟨m₀, m₁, hd, h0, h1, -⟩ := h
  rw [← decodeArgs_eq_some hd, encodeTuple_two]
  have := le_maxL p h0
  have := le_maxL p h1
  simp [Prog.length_frame, NQ]
  omega

open Classical in
/-- **The test of the front program is the validity of the query** (and the state test). -/
theorem cond0_spec (p : PKE.Params) (n : ℕ) (hn : NQ p < n) (q M₀ M₁ : List Bool) (tw : Bool)
    (hpair : ∀ a a', q.take (NQ p + 1) = MultiTapeTM.frame a ++ MultiTapeTM.frame a' →
      a.length < n → a'.length < n → M₀ = a ∧ M₁ = a') :
    cond0 (lensL p) (q.take (NQ p + 1)) M₀ M₁ tw = (decide (ValidQ p q) && tw) := by
  by_cases hv : ValidQ p q
  · have hq := validQ_length p hv
    have ht : q.take (NQ p + 1) = q := List.take_of_length_le (by omega)
    obtain ⟨m₀, m₁, hd, h0, h1, hl⟩ := hv
    have he := decodeArgs_eq_some hd
    rw [encodeTuple_two] at he
    have hl0 := le_maxL p h0
    have hl1 := le_maxL p h1
    obtain ⟨rfl, rfl⟩ := hpair m₀ m₁ (by rw [ht, he]) (by unfold NQ at hn; omega)
      (by unfold NQ at hn; omega)
    rw [decide_eq_true ⟨M₀, M₁, hd, h0, h1, hl⟩]
    simp only [cond0, ht, he, hl, decide_true, Bool.true_and, (mem_lensL p _).mpr h1,
      (mem_lensL p _).mpr h0]
  · rw [decide_eq_false hv, Bool.false_and]
    simp only [cond0, Bool.and_eq_false_iff]
    by_contra hc
    simp only [not_or, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hf, hr⟩, h0⟩, h1⟩, -⟩ := hc
    apply hv
    rw [mem_lensL] at h0 h1
    have hlen : M₀.length = M₁.length := by simpa using congrArg List.length hr
    have hl0 := le_maxL p h0
    have hl1 := le_maxL p h1
    have hCl : (q.take (NQ p + 1)).length ≤ NQ p := by
      rw [← hf]; simp [Prog.length_frame, NQ]; omega
    have ht : q.take (NQ p + 1) = q := by
      rw [List.take_of_length_le]
      by_contra hq
      rw [List.length_take] at hCl
      omega
    refine ⟨M₀, M₁, ?_, h0, h1, hlen⟩
    rw [← ht, ← hf, ← encodeTuple_two]
    exact decodeArgs_two M₀ M₁

end ValidQ

/-! ### Channel `0`: the routine -/

section Ch0

open ElGamalM ElGamalR

theorem lf_front0 (n lim : ℕ) (lens : List ℕ) : (front0 n lim lens).LoopFree := by
  refine ⟨⟨trivial, lf_rdN _ _ _ _, lf_rdN _ _ _ _⟩, ?_⟩
  refine ⟨trivial, lf_frmN _ _ _, trivial, lf_frmN _ _ _, trivial, trivial, trivial, trivial,
    trivial, trivial, loopFree_lookupP _ _, loopFree_lookupP _ _, ?_, trivial, trivial, trivial,
    trivial, trivial, ⟨⟨trivial, lf_frmN _ _ _, lf_snocs _ _⟩, trivial⟩, lf_clrP _ _⟩
  exact ⟨trivial, trivial, trivial, lf_rdN _ _ _ _, trivial, trivial, trivial⟩

theorem cf_front0 (n lim : ℕ) (lens : List ℕ) : (front0 n lim lens).CoinFree := by
  have h1 := cf_rdN (5 : Fin 31) 4 7 n
  have h2 := cf_rdN (6 : Fin 31) 4 7 n
  have h3 := cf_frmN (8 : Fin 31) 9 n
  have h4 := coinFree_lookupP (d := (13 : Fin 31)) (sc := 18) (f := 19) (o := 16) (lenTbl lens) [false]
  have h5 := coinFree_lookupP (d := (14 : Fin 31)) (sc := 18) (f := 19) (o := 17) (lenTbl lens) [false]
  have h6 := cf_rdN (21 : Fin 31) 20 7 n
  have h7 := cf_frmN (24 : Fin 31) 9 n
  have h8 := cf_snocs (24 : Fin 31) lim
  have h9 := cf_clrP (2 : Fin 31) [4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
  simp only [Prog.CoinFree, front0, parse0, rest0, twoP, Prog.coinFreeB, Bool.and_eq_true] at *
  simp_all [Prog.nop, Prog.coinFreeB]

variable (P : DLog.ZpParams) (p : PKE.Params) (M : Machine) (lim wl : ℕ)

/-- The unrolling bound of the programs. -/
def nU : ℕ := NA P p + NQ p + lim + P.width + 2

/-- The bound on the registers. -/
def BB : ℕ := 2 * NA P p + 2 * P.width + 2 * NQ p + 2 * lim + M.time + wl + 8

/-- The prefix phase. -/
noncomputable def phT := takePhase (Op := Fin 1) (NQ p) (eT M)

/-- A register program as a phase with the host's channel. -/
noncomputable def phR (q : Prog 31) :=
  liftOps (ops' := 1) (XProg.compile (XProg.frame (regE M) (XProg.prog q)))

/-- The query phase. -/
noncomputable def phQ := queryPhase (0 : Fin 1) (eQ M)

/-- **The machine of channel `0`.** -/
noncomputable def mc0 :=
  (phT p M).seq ((phR M (front0 (nU P p lim) lim (lensL p))).seq
    (MultiTapePTM.branch (regE M 23) ((phQ M).seq (phR M (ans0 (nU P p lim))))
      (phR M (Prog.nop 0))))

end Ch0

section Ch0Runs

open ElGamalM ElGamalR

variable (P : DLog.ZpParams) (p : PKE.Params) (M : Machine) (lim wl : ℕ)

theorem eT_out : eT M tOut = regE M 2 := rfl
theorem eT_in : eT M tIn = ⟨0, by simp⟩ := rfl
theorem eT_two : eT M 2 = regE M 3 := rfl
theorem eQ_out : eQ M tOut = regE M 25 := rfl
theorem eQ_in : eQ M tIn = regE M 24 := rfl
theorem eQ_two : eQ M 2 = regE M 3 := rfl

theorem stOf_zero (q : List Bool) (regs : Store 31) :
    stOf (regE M) q regs ⟨0, by simp⟩ = q := by
  rw [stOf_out _ _ _ _ (zero_not_reg M)]; simp

theorem regB_of {B : ℕ} (q : List Bool) (regs : Store 31) (h : ∀ r, (regs r).length ≤ B) :
    RegB (regE M) B (stOf (regE M) q regs) := ⟨q, regs, rfl, h⟩

theorem length_encF (s : FSt) (hs : InvF P p s) :
    (encF s).length ≤ 2 * NA P p + 2 * P.width + 2 := by
  rcases s with _ | ⟨a, _ | v⟩
  · simp [encF]
  · have := (hs a none rfl).1
    simp [encF, Prog.encodeTuple_single, Prog.length_frame]; omega
  · have := (hs a (some v) rfl).1
    have := (hs a (some v) rfl).2 v rfl
    simp [encF, encodeTuple_two, Prog.length_frame]; omega

/-- The stores before the prefix phase. -/
def S0 (s : Fin (mS M + 3) → List Bool) : Prop :=
  ∃ q fs, InvF P p fs ∧ s = stOf (regE M) q (regs0 [] (encF fs))

/-- The stores before the front program. -/
def S1 (s : Fin (mS M + 3) → List Bool) : Prop :=
  ∃ q fs, InvF P p fs ∧ s = stOf (regE M) q (in0 (encF fs) (q.take (NQ p + 1)))

open Classical in
/-- The stores after the front program, on an invalid query. -/
def SN (s : Fin (mS M + 3) → List Bool) : Prop :=
  ∃ q fs, InvF P p fs ∧ s = stOf (regE M) q (out0 lim (encF fs) (q.take (NQ p + 1)) false)

/-- The stores after the front program, on a valid query. -/
def SV (s : Fin (mS M + 3) → List Bool) : Prop :=
  ∃ q a v, a.length ≤ NA P p ∧ v.length ≤ P.width ∧ ValidQ p q ∧
    s = stOf (regE M) q (out0 lim (MultiTapeTM.frame a ++ MultiTapeTM.frame v) q true)

/-- The stores after the host's answer. -/
def SA (s : Fin (mS M + 3) → List Bool) : Prop :=
  ∃ q a v c, a.length ≤ NA P p ∧ v.length ≤ P.width ∧ c.length ≤ lim ∧ ValidQ p q ∧
    s = stOf (regE M) q (inA a v (MultiTapeTM.frame q ++ List.replicate lim true) c)

end Ch0Runs

section Ch0SRuns

open ElGamalM ElGamalR

variable (P : DLog.ZpParams) (p : PKE.Params) (M : Machine) (lim wl : ℕ)

/-- The program of a register phase. -/
noncomputable def Fr (q : Prog 31) (s : Fin (mS M + 3) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (mS M + 3) → List Bool) :=
  ProbOracleComp.sample (XProg.denote (XProg.frame (regE M) (XProg.prog q)) s)

/-- The program of the query phase. -/
noncomputable def Fq (s : Fin (mS M + 3) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (mS M + 3) → List Bool) :=
  (fun w => Function.update s (eQ M tOut) (w.take lim)) <$>
    ProbOracleComp.query ((0 : Fin 1), s ⟨0, by simp⟩)

/-- **The program of channel `0`.** -/
noncomputable def F0 (s : Fin (mS M + 3) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (mS M + 3) → List Bool) :=
  pure (Function.update s (eT M tOut) ((s (eT M tIn)).take (NQ p + 1))) >>= fun s₁ =>
    Fr M (front0 (nU P p lim) lim (lensL p)) s₁ >>= fun s₂ =>
      if s₂ (regE M 23) = [] then Fr M (Prog.nop 0) s₂
      else Fq M lim s₂ >>= Fr M (ans0 (nU P p lim))

/-- The clock of the valid branch. -/
noncomputable def tV : ℕ :=
  queryTime (NQ p) lim + pcount (ans0 (nU P p lim)) *
    (2 * (BB P p M lim wl + pcount (ans0 (nU P p lim))) + 5)

/-- **The clock of channel `0`.** -/
noncomputable def T0 : ℕ :=
  takeTime (NQ p) + (pcount (front0 (nU P p lim) lim (lensL p)) *
    (2 * (BB P p M lim wl + pcount (front0 (nU P p lim) lim (lensL p))) + 5) +
    (tV P p M lim wl + 1))

open Classical in
theorem front_out (q : List Bool) (fs : FSt) (hfs : InvF P p fs) :
    Prog.run (front0 (nU P p lim) lim (lensL p)) (in0 (encF fs) (q.take (NQ p + 1))) =
      out0 lim (encF fs) (q.take (NQ p + 1)) (decide (ValidQ p q) && two fs) := by
  classical
  have hn : NA P p < nU P p lim := by unfold nU; omega
  obtain ⟨M₀, M₁, hpair, hrun⟩ := run_front0 (nU P p lim) lim (lensL p) (encF fs)
    (q.take (NQ p + 1)) (two fs) (by simp [nU]; omega) (encF_cases (nU P p lim) P p fs hfs hn)
  rw [hrun, cond0_spec p (nU P p lim) (by unfold nU; omega) q M₀ M₁ (two fs) hpair]

theorem len_out0 (st C : List Bool) (b : Bool) (r : Fin 31) :
    (out0 lim st C b r).length ≤ st.length + 2 * C.length + lim + 2 := by
  simp only [out0]
  split_ifs <;> (try simp only [List.length_append, Prog.length_frame, List.length_replicate,
    List.length_cons, List.length_nil]) <;> (try split_ifs) <;> (try simp only [List.length_append,
    Prog.length_frame, List.length_replicate, List.length_cons, List.length_nil]) <;> omega

theorem len_inA (a v Q c : List Bool) (r : Fin 31) :
    (inA a v Q c r).length ≤ 2 * a.length + 2 * v.length + Q.length + c.length + 3 := by
  simp only [inA]
  split_ifs <;> (try simp only [List.length_append, Prog.length_frame, List.length_replicate,
    List.length_cons, List.length_nil]) <;> (try split_ifs) <;> (try simp only [List.length_append,
    Prog.length_frame, List.length_replicate, List.length_cons, List.length_nil]) <;> omega

theorem len_in0 (st C : List Bool) (r : Fin 31) :
    (in0 st C r).length ≤ st.length + C.length := by
  simp only [in0]
  split_ifs <;> first | omega | (simp only [List.length_nil]; omega)

theorem out0_upd (a v q c : List Bool) :
    Function.update (out0 lim (MultiTapeTM.frame a ++ MultiTapeTM.frame v) q true) 25 c =
      inA a v (MultiTapeTM.frame q ++ List.replicate lim true) c := by
  funext r
  fin_cases r <;> simp [out0, inA, Function.update_apply]

theorem regs0_upd (st C : List Bool) : Function.update (regs0 [] st) 2 C = in0 st C := by
  funext r
  fin_cases r <;> simp [regs0, in0, Function.update_apply]

theorem supp_Fr (q : Prog 31) (hcf : q.CoinFree) (q' : List Bool) (regs : Store 31)
    {a : Fin (mS M + 3) → List Bool} (h : Supp (Fr M q (stOf (regE M) q' regs)) a) :
    a = stOf (regE M) q' (Prog.run q regs) := by
  unfold Fr at h
  rw [denote_reg _ q hcf] at h
  have := supp_sample h
  simpa using this

open Classical in
/-- **Channel `0` as a phase on stores.** -/
theorem sruns_mc0 :
    SRuns (mc0 P p M lim) (T0 P p M lim wl) (S0 P p M) (F0 P p M lim) := by
  have hT := (srunsTake (Op := Fin 1) (NQ p) (eT M)).mono (t' := takeTime (NQ p)) le_rfl
    (P' := S0 P p M) (by
      rintro s ⟨q, fs, -, rfl⟩
      rw [eT_out, eT_two, stOf_reg, stOf_reg]
      exact ⟨rfl, rfl⟩)
  have hF := (srunsReg (ops' := 1) (regE M) (front0 (nU P p lim) lim (lensL p))
    (lf_front0 _ _ _) (BB P p M lim wl)).mono le_rfl (P' := S1 P p M) (by
      rintro s ⟨q, fs, hfs, rfl⟩
      refine regB_of M q _ fun r => (len_in0 _ _ r).trans ?_
      have := length_encF P p fs hfs
      have := List.length_take_le (NQ p + 1) q
      unfold BB; omega)
  have hQ := (srunsQuery (0 : Fin 1) (eQ M) lim (NQ p) (fun s => s ⟨0, by simp⟩)).mono le_rfl
    (P' := SV P p M lim) (by
      rintro s ⟨q, a, v, -, -, hv, rfl⟩
      rw [eQ_in, eQ_out, eQ_two, stOf_reg, stOf_reg, stOf_reg, stOf_zero]
      exact ⟨by simp [out0], validQ_length p hv, by simp [out0], by simp [out0]⟩)
  have hA := (srunsReg (ops' := 1) (regE M) (ans0 (nU P p lim)) (lf_ans0 _) (BB P p M lim wl))
  have hN := (srunsReg (ops' := 1) (regE M) (Prog.nop 0) trivial (BB P p M lim wl)).mono
    (t' := tV P p M lim wl) (by
      have h1 : pcount (Prog.nop (0 : Fin 31)) = 1 := rfl
      rw [h1]; unfold tV; rw [pcount_ans0]; nlinarith)
    (P' := SN P p M lim) (by
      rintro s ⟨q, fs, hfs, rfl⟩
      refine regB_of M q _ fun r => (len_out0 lim _ _ _ r).trans ?_
      have := length_encF P p fs hfs
      have := List.length_take_le (NQ p + 1) q
      unfold BB; omega)
  have hV := hQ.seq hA (by
    rintro s ⟨q, a, v, ha, hv', hq, rfl⟩ x hx
    obtain ⟨w, -, rfl⟩ := supp_map hx
    rw [eQ_out, stOf_update]
    rw [out0_upd]
    refine regB_of M q _ fun r => (len_inA _ _ _ _ r).trans ?_
    have := validQ_length p hq
    have := List.length_take_le lim w
    simp only [List.length_append, Prog.length_frame, List.length_replicate]
    unfold BB; omega)
  have hBr := SRuns.branch (regE M 23) hV hN
  have hFB := hF.seq hBr (by
    rintro s ⟨q, fs, hfs, rfl⟩ x hx
    rw [supp_Fr M _ (cf_front0 _ _ _) q _ hx, front_out P p lim q fs hfs, stOf_reg]
    by_cases hb : (decide (ValidQ p q) && two fs) = true
    · rw [hb]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨hv, htw⟩ := hb
      have ht : q.take (NQ p + 1) = q := List.take_of_length_le (by have := validQ_length p hv; omega)
      rcases fs with _ | ⟨a, _ | v⟩
      · simp [two] at htw
      · simp [two] at htw
      · refine ⟨fun _ => ⟨q, a, v, (hfs a (some v) rfl).1, (hfs a (some v) rfl).2 v rfl, hv, ?_⟩,
          fun h => by simp [out0] at h⟩
        rw [ht]
        simp [encF, encodeTuple_two]
    · simp only [Bool.not_eq_true] at hb
      rw [hb]
      exact ⟨fun h => by simp [out0] at h, fun _ => ⟨q, fs, hfs, rfl⟩⟩)
  refine hT.seq hFB ?_
  rintro s ⟨q, fs, hfs, rfl⟩ x hx
  rw [supp_pure hx, eT_out, eT_in, stOf_zero, stOf_update, regs0_upd]
  exact ⟨q, fs, hfs, rfl⟩

end Ch0SRuns

section Ch0Law

open ElGamalM ElGamalR

variable (P : DLog.ZpParams) (p : PKE.Params) (M : Machine) (lim wl : ℕ)

theorem out0_false (st C : List Bool) : out0 lim st C false = regs0 [] st := by
  funext r
  fin_cases r <;> simp [out0, regs0]

theorem runWith_Fr {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : Prog 31)
    (hcf : q.CoinFree) (q' : List Bool) (regs : Store 31)
    (G : (Fin (mS M + 3) → List Bool) →
      ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (mS M + 3) → List Bool))
    (u : τ) :
    ProbOracleComp.runWith O' (Fr M q (stOf (regE M) q' regs) >>= G) u =
      ProbOracleComp.runWith O' (G (stOf (regE M) q' (Prog.run q regs))) u := by
  unfold Fr
  rw [denote_reg _ q hcf, ProbOracleComp.runWith_sample_bind]
  simp

theorem runWith_Fr' {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : Prog 31)
    (hcf : q.CoinFree) (q' : List Bool) (regs : Store 31) (u : τ) :
    ProbOracleComp.runWith O' (Fr M q (stOf (regE M) q' regs)) u =
      PMF.pure (stOf (regE M) q' (Prog.run q regs), u) := by
  unfold Fr
  rw [denote_reg _ q hcf, ProbOracleComp.runWith_sample]
  simp

open Classical in
/-- The joint oracle on channel `0` when the query is not valid or the state has no `g^β`. -/
theorem fwdOracle_zero_invalid {τ : Type} (D : PMF ℕ)
    (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : List Bool) (fs : FSt) (u : τ)
    (h : (decide (ValidQ p q) && two fs) = false) :
    fwdOracle P p D O' (0, q) (fs, u) = PMF.pure ([], (fs, u)) := by
  have h0 : ((0 : Fin 2) = 1) = False := by simp
  unfold fwdOracle
  simp only [h0, if_false]
  rcases fs with _ | ⟨a, _ | v⟩
  · rfl
  · rfl
  · simp only [two, Bool.and_true, decide_eq_false_iff_not] at h
    simp only
    rcases hq : decodeArgs 2 q with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
    all_goals try rfl
    simp only
    rw [if_neg]
    rintro ⟨h0, h1, hl⟩
    exact h ⟨m₀, m₁, hq, h0, h1, hl⟩

/-- The joint oracle on channel `0` for a valid query and a state with `g^β`. -/
theorem fwdOracle_zero_valid {τ : Type} (D : PMF ℕ)
    (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q a v : List Bool) (u : τ)
    (hq : ValidQ p q) :
    fwdOracle P p D O' (0, q) (some (a, some v), u) =
      (O' (0, q) u).map fun r => (encodeTuple [v, r.1], (some (a, none), r.2)) := by
  obtain ⟨m₀, m₁, hd, h0, h1, hl⟩ := hq
  have h0' : ((0 : Fin 2) = 1) = False := by simp
  unfold fwdOracle
  simp only [h0', if_false, hd]
  rw [if_pos ⟨h0, h1, hl⟩]

open Classical in
/-- **The law of channel `0`.** -/
theorem law_ch0 {τ : Type} (D : PMF ℕ) (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ lim) (q : List Bool) (fs : FSt)
    (hfs : InvF P p fs) (u : τ) :
    ProbOracleComp.runWith O' (F0 P p M lim (Inline.layout q [] (encF fs))) u =
      (fwdOracle P p D O' (0, q) (fs, u)).map
        fun r => (Inline.layout q r.1 (encF r.2.1), r.2.2) := by
  rw [layout_eq]
  unfold F0
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
  simp only
  rw [eT_out, eT_in, stOf_zero, stOf_update, regs0_upd, runWith_Fr M _ _ (cf_front0 _ _ _),
    front_out P p lim q fs hfs, stOf_reg]
  by_cases hb : (decide (ValidQ p q) && two fs) = true
  · have hb' := hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
    obtain ⟨hv, htw⟩ := hb'
    have ht : q.take (NQ p + 1) = q :=
      List.take_of_length_le (by have := validQ_length p hv; omega)
    rcases fs with _ | ⟨a, _ | v⟩
    · simp [two] at htw
    · simp [two] at htw
    rw [hb, if_neg (by simp [out0]), fwdOracle_zero_valid P p D O' q a v u hv, ht]
    have hst : encF (some (a, some v)) = MultiTapeTM.frame a ++ MultiTapeTM.frame v := by
      simp [encF, encodeTuple_two]
    have ha := (hfs a (some v) rfl).1
    have hv' := (hfs a (some v) rfl).2 v rfl
    rw [hst]
    unfold Fq
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      stOf_zero, PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ (fun r hr => ?_)
    simp only [Function.comp_apply, Prod.map, id]
    have hr' := hO' _ _ r hr
    rw [eQ_out, stOf_update, out0_upd, runWith_Fr' M O' _ (cf_ans0 _),
      run_ans0 (nU P p lim) a v _ _ (by unfold nU; omega) (by unfold nU; omega)
        (by have := List.length_take_le lim r.1; unfold nU; omega),
      List.take_of_length_le hr', layout_eq]
    have hR : (fun x : Fin 31 => if x = 0 then MultiTapeTM.frame v ++ MultiTapeTM.frame r.1
        else if x = 1 then MultiTapeTM.frame a else []) =
        regs0 (encodeTuple [v, r.1]) (encF (some (a, none))) := by
      funext x
      fin_cases x <;> simp [regs0, encF, Prog.encodeTuple_single, encodeTuple_two]
    rw [hR]
  · simp only [Bool.not_eq_true] at hb
    rw [hb, if_pos (by simp [out0]), runWith_Fr' M O' (Prog.nop 0) rfl, fwdOracle_zero_invalid P p D O' q fs u hb]
    simp only [PMF.pure_map, Prog.run_nop, out0_false]
    rw [layout_eq]

end Ch0Law

/-! ### Channel `1`: the routine -/

section Ch1

open ElGamalM ElGamalR

variable (P : DLog.ZpParams) (p : PKE.Params) (M : Machine) (lim : ℕ) (w₀ : List Bool)

/-- Write the machines' input. -/
def pre1 : Prog 31 := putW 29 w₀

/-- Move the first output away. -/
def mov1 : Prog 31 := .seq (.prim (.copy 27 30)) (.prim (.clear 30))

/-- The machine phase with the host's channel. -/
noncomputable def phM := liftOps (ops' := 1) (machPhase M (eB M))

/-- **The machine of channel `1`.** -/
noncomputable def mc1 :=
  (phR M (pre1 w₀)).seq ((phM M).seq ((phR M mov1).seq ((phM M).seq
    (phR M (post1 (nU P p lim))))))

/-- The program of the machine phase. -/
noncomputable def Fm (s : Fin (mS M + 3) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (mS M + 3) → List Bool) :=
  ProbOracleComp.sample ((fun w => Function.update s (eB M (outW M)) w) <$>
    M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (s (eB M (inW M))))

/-- **The program of channel `1`.** -/
noncomputable def F1 (s : Fin (mS M + 3) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (mS M + 3) → List Bool) :=
  Fr M (pre1 w₀) s >>= fun s => Fm M s >>= fun s => Fr M mov1 s >>= fun s => Fm M s >>=
    Fr M (post1 (nU P p lim))

/-- The registers after the preparation. -/
def u1 (st : List Bool) : Store 31 := fun r => if r = 1 then st else if r = 29 then w₀ else []

/-- The registers after the first machine. -/
def u2 (st w : List Bool) : Store 31 :=
  fun r => if r = 1 then st else if r = 29 then w₀ else if r = 30 then w else []

/-- The registers after the move. -/
def u3 (st w : List Bool) : Store 31 :=
  fun r => if r = 1 then st else if r = 27 then w else if r = 29 then w₀ else []

theorem run_pre1 (st : List Bool) : Prog.run (pre1 w₀) (regs0 [] st) = u1 w₀ st := by
  rw [pre1, run_putW]
  funext r
  fin_cases r <;> simp [regs0, u1, Function.update_apply]

theorem run_mov1 (st w : List Bool) : Prog.run mov1 (u2 w₀ st w) = u3 w₀ st w := by
  simp only [mov1, Prog.run_seq, Prog.run_prim]
  funext r
  fin_cases r <;> simp [Prim.apply, u2, u3, Function.update_apply]

theorem u1_upd (st w : List Bool) : Function.update (u1 w₀ st) 30 w = u2 w₀ st w := by
  funext r
  fin_cases r <;> simp [u1, u2, Function.update_apply]

theorem u3_upd (st w w' : List Bool) :
    Function.update (u3 w₀ st w) 30 w' = in1' st w w₀ w' := by
  funext r
  fin_cases r <;> simp [u3, in1', Function.update_apply]

/-- The machine phase on a register store whose output register is blank. -/
theorem mach_pre (q : List Bool) (regs : Store 31) (h30 : regs 30 = []) :
    ∀ j, j ≠ inW M → stOf (regE M) q regs (eB M j) = [] := by
  intro j hj
  by_cases ho : j = outW M
  · subst ho; rw [← regE_30, stOf_reg, h30]
  · rw [stOf_out _ _ _ _ (eB_not_reg M j hj ho)]
    have : (eB M j).val ≠ 0 := by show 30 + j.val ≠ 0; omega
    simp [this]

theorem supp_Fm (q : List Bool) (regs : Store 31) {a : Fin (mS M + 3) → List Bool}
    (h : Supp (Fm M (stOf (regE M) q regs)) a) :
    ∃ w ∈ (M.run (regs 29)).support, a = stOf (regE M) q (Function.update regs 30 w) := by
  unfold Fm at h
  have h1 := supp_sample h
  rw [ProbComp.eval_map] at h1
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h1
  rw [← regE_29, stOf_reg] at hw
  exact ⟨w, hw, by rw [← regE_30, stOf_update]⟩

end Ch1

section Ch1SRuns

open ElGamalM ElGamalR

variable (P : DLog.ZpParams) (p : PKE.Params) (M : Machine) (lim : ℕ) (w₀ : List Bool)

/-- The clock of a register program. -/
def tR (q : Prog 31) (B : ℕ) : ℕ := pcount q * (2 * (B + pcount q) + 5)

/-- **The clock of channel `1`.** -/
noncomputable def T1 : ℕ :=
  tR (pre1 w₀) (BB P p M lim w₀.length) + (machTime M + (tR mov1 (BB P p M lim w₀.length) +
    (machTime M + tR (post1 (nU P p lim)) (BB P p M lim w₀.length))))

def V1 (s : Fin (mS M + 3) → List Bool) : Prop :=
  ∃ q fs, InvF P p fs ∧ s = stOf (regE M) q (u1 w₀ (encF fs))
def V2 (s : Fin (mS M + 3) → List Bool) : Prop :=
  ∃ q fs w, InvF P p fs ∧ w ∈ (M.run w₀).support ∧ s = stOf (regE M) q (u2 w₀ (encF fs) w)
def V3 (s : Fin (mS M + 3) → List Bool) : Prop :=
  ∃ q fs w, InvF P p fs ∧ w ∈ (M.run w₀).support ∧ s = stOf (regE M) q (u3 w₀ (encF fs) w)
def V4 (s : Fin (mS M + 3) → List Bool) : Prop :=
  ∃ q fs w w', InvF P p fs ∧ w ∈ (M.run w₀).support ∧ w' ∈ (M.run w₀).support ∧
    s = stOf (regE M) q (in1' (encF fs) w w₀ w')

theorem lf_mov1 : mov1.LoopFree := ⟨trivial, trivial⟩
theorem cf_mov1 : mov1.CoinFree := rfl

/-- **Channel `1` as a phase on stores.** -/
theorem sruns_mc1 :
    SRuns (mc1 P p M lim w₀) (T1 P p M lim w₀) (S0 P p M) (F1 P p M lim w₀) := by
  have hBB : 2 * NA P p + 2 * P.width + 2 + w₀.length + M.time ≤ BB P p M lim w₀.length := by
    unfold BB; omega
  have hE := (srunsReg (ops' := 1) (regE M) (post1 (nU P p lim)) (lf_post1 _)
    (BB P p M lim w₀.length)).mono le_rfl (P' := V4 P p M w₀) (by
      rintro s ⟨q, fs, w, w', hfs, hw, hw', rfl⟩
      have := length_encF P p fs hfs
      have := length_le_time_of_mem M _ _ hw
      have := length_le_time_of_mem M _ _ hw'
      refine regB_of M q _ fun r => ?_
      simp only [in1']; split_ifs <;> first | omega | (simp only [List.length_nil]; omega))
  have hD := ((srunsMach (n := mS M + 3) M (eB M)).lift (ops' := 1)).mono le_rfl
    (P' := V3 P p M w₀) (by
      rintro s ⟨q, fs, w, -, -, rfl⟩
      exact mach_pre M q _ (by simp [u3]))
  have hDE := hD.seq hE (by
    rintro s ⟨q, fs, w, hfs, hw, rfl⟩ x hx
    obtain ⟨w', hw', rfl⟩ := supp_Fm M q _ hx
    simp only [u3, show (29 : Fin 31) ≠ 1 by decide, show (29 : Fin 31) ≠ 27 by decide,
      if_false, if_true] at hw'
    exact ⟨q, fs, w, w', hfs, hw, hw', by rw [u3_upd]⟩)
  have hC := (srunsReg (ops' := 1) (regE M) mov1 lf_mov1 (BB P p M lim w₀.length)).mono le_rfl
    (P' := V2 P p M w₀) (by
      rintro s ⟨q, fs, w, hfs, hw, rfl⟩
      have := length_encF P p fs hfs
      have := length_le_time_of_mem M _ _ hw
      refine regB_of M q _ fun r => ?_
      simp only [u2]; split_ifs <;> first | omega | (simp only [List.length_nil]; omega))
  have hCDE := hC.seq hDE (by
    rintro s ⟨q, fs, w, hfs, hw, rfl⟩ x hx
    rw [supp_Fr M _ cf_mov1 q _ hx, run_mov1]
    exact ⟨q, fs, w, hfs, hw, rfl⟩)
  have hB := ((srunsMach (n := mS M + 3) M (eB M)).lift (ops' := 1)).mono le_rfl
    (P' := V1 P p M w₀) (by
      rintro s ⟨q, fs, -, rfl⟩
      exact mach_pre M q _ (by simp [u1]))
  have hBCDE := hB.seq hCDE (by
    rintro s ⟨q, fs, hfs, rfl⟩ x hx
    obtain ⟨w, hw, rfl⟩ := supp_Fm M q _ hx
    simp only [u1, show (29 : Fin 31) ≠ 1 by decide, if_false, if_true] at hw
    exact ⟨q, fs, w, hfs, hw, by rw [u1_upd]⟩)
  have hA := (srunsReg (ops' := 1) (regE M) (pre1 w₀) (loopFree_putW _ _)
    (BB P p M lim w₀.length)).mono le_rfl (P' := S0 P p M) (by
      rintro s ⟨q, fs, hfs, rfl⟩
      have := length_encF P p fs hfs
      refine regB_of M q _ fun r => ?_
      simp only [regs0]; split_ifs <;> first | omega | (simp only [List.length_nil]; omega))
  exact hA.seq hBCDE (by
    rintro s ⟨q, fs, hfs, rfl⟩ x hx
    rw [supp_Fr M (pre1 w₀) (coinFree_putW _ _) q _ hx, run_pre1]
    exact ⟨q, fs, hfs, rfl⟩)

end Ch1SRuns

section Ch1Law

open ElGamalM ElGamalR

variable (P : DLog.ZpParams) (p : PKE.Params) (M : Machine) (lim : ℕ) (w₀ : List Bool)

theorem runWith_Fm {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : List Bool)
    (regs : Store 31)
    (G : (Fin (mS M + 3) → List Bool) →
      ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (mS M + 3) → List Bool))
    (u : τ) :
    ProbOracleComp.runWith O' (Fm M (stOf (regE M) q regs) >>= G) u =
      (M.run (regs 29)).bind fun w =>
        ProbOracleComp.runWith O' (G (stOf (regE M) q (Function.update regs 30 w))) u := by
  unfold Fm
  rw [ProbOracleComp.runWith_sample_bind, ProbComp.eval_map, PMF.bind_map, ← regE_29, stOf_reg]
  refine congrArg _ (funext fun w => ?_)
  simp only [Function.comp_apply]
  rw [← regE_30, stOf_update]

theorem in1_eq (o₁ w o₂ : List Bool) : in1 o₁ w o₂ = in1' [] o₁ w o₂ := by
  funext r
  fin_cases r <;> simp [in1, in1']

/-- **The law of channel `1`**, for a machine whose output on `w₀` is the frame of `A`'s input
`view (g^α)`, `α ← D`, followed by a fixed word. -/
theorem law_ch1 {τ : Type} (D : PMF ℕ) (R : List Bool)
    (hM : M.run w₀ = D.map fun α => MultiTapeTM.frame (PKE.view p (P.elt α)) ++ R)
    (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : List Bool) (fs : FSt)
    (hfs : InvF P p fs) (u : τ) :
    ProbOracleComp.runWith O' (F1 P p M lim w₀ (Inline.layout q [] (encF fs))) u =
      (fwdOracle P p D O' (1, q) (fs, u)).map
        fun r => (Inline.layout q r.1 (encF r.2.1), r.2.2) := by
  have hn : NA P p < nU P p lim := by unfold nU; omega
  rw [layout_eq]
  unfold F1
  rw [runWith_Fr M O' (pre1 w₀) (coinFree_putW _ _), run_pre1, runWith_Fm]
  simp only [u1, show (29 : Fin 31) ≠ 1 by decide, if_false, if_true]
  simp_rw [u1_upd]
  simp_rw [runWith_Fr M O' _ cf_mov1, run_mov1, runWith_Fm]
  simp only [u3, show (29 : Fin 31) ≠ 1 by decide, show (29 : Fin 31) ≠ 27 by decide, if_false,
    if_true]
  simp_rw [u3_upd, runWith_Fr' M O' _ (cf_post1 _)]
  have h1 : ((1 : Fin 2) = 1) = True := by simp
  rcases fs with _ | ⟨a, x⟩
  · simp only [encF]
    simp_rw [← in1_eq]
    rw [hM, PMF.bind_map]
    simp only [fwdOracle, h1, if_true, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun α => ?_)
    simp only [Function.comp_apply]
    rw [PMF.bind_map]
    refine congrArg _ (funext fun β => ?_)
    simp only [Function.comp_apply]
    have hv : PKE.view p (P.elt β) =
        MultiTapeTM.frame (PKE.paramsWord p) ++ MultiTapeTM.frame (P.elt β) := by
      simp [PKE.view, encodeTuple_two]
    rw [hv, run_post1_blank (nU P p lim) _ (PKE.paramsWord p) (P.elt β) R R w₀
      (by rw [length_view]; exact hn) (by rw [← hv, length_view]; exact hn), layout_eq]
    have hR : (fun r : Fin 31 => if r = 0 then PKE.view p (P.elt α) else if r = 1 then
        MultiTapeTM.frame (PKE.view p (P.elt α)) ++ MultiTapeTM.frame (P.elt β) else []) =
        regs0 (PKE.view p (P.elt α)) (encF (some (PKE.view p (P.elt α), some (P.elt β)))) := by
      funext r
      fin_cases r <;> simp [regs0, encF, encodeTuple_two]
    rw [hR]
    rfl
  · have ha := (hfs a x rfl).1
    obtain ⟨rest, hrest⟩ : ∃ rest, encF (some (a, x)) = MultiTapeTM.frame a ++ rest := by
      rcases x with _ | v
      · exact ⟨[], by simp [encF, Prog.encodeTuple_single]⟩
      · exact ⟨MultiTapeTM.frame v, by simp [encF, encodeTuple_two]⟩
    rw [hrest]
    simp_rw [run_post1_some (nU P p lim) a rest _ _ _ (by omega)]
    rw [PMF.bind_const, PMF.bind_const]
    simp only [fwdOracle, h1, if_true, PMF.pure_map]
    rw [hrest, layout_eq]
    rfl

end Ch1Law

/-! ### The kit -/

section Kit

open ElGamalM ElGamalR

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

/-- The machine of the preparation of the KDF wrapper. -/
noncomputable abbrev MQ : Machine := ElGamalP.machQ P p secK zLen t

/-- The fixed input of the machines of channel `1`. -/
def w0 : List Bool :=
  encodeTuple [ElG.pwK P secK zLen, P.elt 0, List.replicate zLen false]

/-- **The forwarding routines.** -/
noncomputable def Hf (o : Fin 2) : Relay.FwdRoutine (mS (MQ P p secK zLen t) + 3) 1 :=
  if o = 0 then
    fwdF (mc0 P p (MQ P p secK zLen t) (TE e))
      (T0 P p (MQ P p secK zLen t) (TE e) (w0 P secK zLen).length)
  else
    fwdF (mc1 P p (MQ P p secK zLen t) (TE e) (w0 P secK zLen))
      (T1 P p (MQ P p secK zLen t) (TE e) (w0 P secK zLen))

theorem run_MQ (hv : P.Valid) :
    (MQ P p secK zLen t).run (w0 P secK zLen) = (NumberKit.expSampler P.q t).map
      fun α => MultiTapeTM.frame (PKE.view p (P.elt α)) ++
        encodeTuple [P.elt 0, List.replicate zLen false] := by
  rw [MQ, w0, ElGamalP.run_machQ p secK zLen hv t 0 _ (by simp)]
  refine congrArg (fun f => PMF.map f _) (funext fun α => ?_)
  rw [Prog.encodeTuple_cons]
  rfl

/-- **The routines realize the joint oracle.** -/
theorem runs_Hf (hv : P.Valid) (τ : Type) (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ TE e) (o : Fin 2) (q : List Bool)
    (s : FSt) (hs : InvF P p s) :
    Relay.FwdRuns O' (Hf P p secK zLen t e o) (Inline.layout q [] (encF s))
      (fun u => (fwdOracle P p (NumberKit.expSampler P.q t) O' (o, q) (s, u)).map
        fun r => (Inline.layout q r.1 (encF r.2.1), r.2.2)) := by
  have hS0 : S0 P p (MQ P p secK zLen t) (Inline.layout q [] (encF s)) :=
    ⟨q, s, hs, layout_eq _ q [] _⟩
  fin_cases o
  · have h := fwdRuns_of_sruns O' _ _ (sruns_mc0 P p (MQ P p secK zLen t) (TE e)
      (w0 P secK zLen).length) _ hS0
    simp only [Hf, if_true]
    simp only [Fin.zero_eta, Fin.isValue]
    have e : (fun u => ProbOracleComp.runWith O' (F0 P p (MQ P p secK zLen t) (TE e)
        (Inline.layout q [] (encF s))) u) = fun u =>
        (fwdOracle P p (NumberKit.expSampler P.q t) O' (0, q) (s, u)).map
          fun r => (Inline.layout q r.1 (encF r.2.1), r.2.2) :=
      funext fun u => law_ch0 P p _ _ _ O' hO' q s hs u
    rw [e] at h
    exact h
  · have h := fwdRuns_of_sruns O' _ _ (sruns_mc1 P p (MQ P p secK zLen t) (TE e)
      (w0 P secK zLen)) _ hS0
    simp only [Hf, show ((1 : Fin 2) = 0) = False by decide, if_false]
    have e : (fun u => ProbOracleComp.runWith O' (F1 P p (MQ P p secK zLen t) (TE e)
        (w0 P secK zLen) (Inline.layout q [] (encF s))) u) = fun u =>
        (fwdOracle P p (NumberKit.expSampler P.q t) O' (1, q) (s, u)).map
          fun r => (Inline.layout q r.1 (encF r.2.1), r.2.2) :=
      funext fun u => law_ch1 P p _ _ _ _ _ (run_MQ P p secK zLen t hv) O' q s hs u
    rw [e] at h
    exact h

end Kit

/-! ### Counting -/

section Count

theorem size_le_pcount {k : ℕ} : ∀ (q : Prog k), q.LoopFree → q.size ≤ 60 * pcount q
  | .prim a, _ => by
    simp only [Prog.size, pcount]
    cases a <;> simp [Prim.pad]
  | .coin _, _ => by simp [Prog.size, pcount]
  | .seq a b, h => by
    have := size_le_pcount a h.1; have := size_le_pcount b h.2
    simp only [Prog.size, pcount]; omega
  | .ifBlank _ a b, h => by
    have := size_le_pcount a h.1; have := size_le_pcount b h.2
    simp only [Prog.size, pcount]; omega
  | .ifBit _ a b, h => by
    have := size_le_pcount a h.1; have := size_le_pcount b h.2
    simp only [Prog.size, pcount]; omega
  | .loop _ _, h => h.elim

theorem pcount_front0 (n lim : ℕ) (lens : List ℕ) :
    pcount (front0 n lim lens) ≤ 39 * n + 2 * lookCount (lenTbl lens) [false] + lim + 70 := by
  simp only [front0, parse0, rest0, twoP, pcount, ElGamalM.pcount_rdN, ElGamalM.pcount_frmN,
    pcount_lookupP,
    pcount_snocs, pcount_clrP, List.length_cons, List.length_nil, Prog.nop]
  omega

theorem lookCount_lenTbl (lens : List ℕ) (L : ℕ) (h : ∀ l ∈ lens, l ≤ L) :
    lookCount (lenTbl lens) [false] ≤ lens.length * (L + 5) + 2 := by
  have := lookCount_le (B := L + 1) (lenTbl lens) [false] (by
    intro x hx
    simp only [lenTbl, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    have := h l hl
    simp; omega)
  have hl : (lenTbl lens).length = lens.length := by simp [lenTbl]
  rw [hl, show L + 1 + 4 = L + 5 by omega] at this
  simpa using this

end Count

section States

open ElGamalM ElGamalR MultiTapeTM

variable (P : DLog.ZpParams) (p : PKE.Params) (M : Machine) (lim : ℕ) (w₀ : List Bool)

theorem natCard_phR (q : Prog 31) :
    Nat.card (XProg.frame (regE M) (XProg.prog q)).State = q.size := by
  rw [Nat.card_eq_fintype_card, XProg.card_state]
  rfl

theorem card_mc0 (T : ℕ) :
    Fintype.card (fwdF (mc0 P p M lim) T).State =
      (2 * NQ p + 10) + ((front0 (nU P p lim) lim (lensL p)).size +
        ((Nat.card (MarkWorkState ⊕ ((MultiTapePTM.QueryTakeState ⊕ RewindState) ⊕
          RewindWorkState) ⊕ MarkWorkState) + (ans0 (nU P p lim)).size) +
          (Prog.nop (0 : Fin 31)).size + 1)) := by
  rw [states_fwdF]
  rw [Nat.card_sum, natCard_takePhase, Nat.card_sum, Finite.card_option, Nat.card_sum,
    Nat.card_sum, natCard_phR, natCard_phR, natCard_phR]

theorem card_mc1 (T : ℕ) :
    Fintype.card (fwdF (mc1 P p M lim w₀) T).State =
      (pre1 w₀).size + (machStates M + (mov1.size + (machStates M +
        (post1 (nU P p lim)).size))) := by
  rw [states_fwdF]
  have hT := natCard_tidyState M
  have hm : machStates M = 2 + ((1 + M.states * (M.time + 1)) + (4 * M.tapes + 3) + 2) + 2 := rfl
  have h2 : Nat.card MarkWorkState = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  have h3 : Nat.card RewindWorkState = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  simp only [Nat.card_sum, natCard_phR] at hT ⊢
  rw [h2, h3, hT, hm]
  ring

end States

/-! ### Bounds -/

section Bounds

open ElGamalM ElGamalR ElGamalM.ElG

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

/-- The size parameter. -/
abbrev XX : ℕ := ElGamal.sizeX P p secK secS zLen t h e

/-- The unit of the bounds: `(100 + KM) X^4`. -/
abbrev GG : ℕ := (100 + ElG.KM) * XX P p secK secS zLen t h e ^ 4

theorem one_le_XX : 1 ≤ XX P p secK secS zLen t h e := by
  simp only [XX, ElGamal.sizeX]; omega

theorem XX_le_GG : XX P p secK secS zLen t h e ≤ GG P p secK secS zLen t h e := by
  have h1 := one_le_XX P p secK secS zLen t h e
  set X := XX P p secK secS zLen t h e
  have : X ≤ X ^ 4 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  simp only [GG]
  nlinarith

theorem XX2_le_GG : XX P p secK secS zLen t h e ^ 2 ≤ GG P p secK secS zLen t h e := by
  have h1 := one_le_XX P p secK secS zLen t h e
  set X := XX P p secK secS zLen t h e
  have : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  simp only [GG]
  nlinarith

theorem one_le_GG : 1 ≤ GG P p secK secS zLen t h e :=
  (one_le_XX P p secK secS zLen t h e).trans (XX_le_GG P p secK secS zLen t h e)

theorem cost_MQ_le (hv : P.Valid) : (MQ P p secK zLen t).cost ≤ GG P p secK secS zLen t h e := by
  have := ElGamalP.cost_machQ P p secK secS zLen t h e hv
  simp only [GG, XX]
  have h4 : ElG.X P p secK secS zLen t h e = ElGamal.sizeX P p secK secS zLen t h e := rfl
  rw [h4] at this
  show (ElGamalP.machQ P p secK zLen t).cost ≤ _
  exact this.trans (Nat.mul_le_mul_right _ (by omega))

theorem tapes_le_cost (M : Machine) : 3 ^ M.tapes ≤ M.cost := by
  have hs1 : 1 ≤ M.states := Fin.pos M.machine.initial
  have : 3 ^ M.tapes ≤ M.descLen := by
    unfold Machine.descLen Machine.entryBits
    simp only [pow_zero, mul_one, mul_zero, add_zero]
    have : 1 ≤ 4 + 4 * M.tapes + Nat.size 0 + M.states.size := by omega
    calc 3 ^ M.tapes = 1 * 3 ^ M.tapes * 1 := by ring
      _ ≤ 6 * M.states * 3 ^ M.tapes * (4 + 4 * M.tapes + Nat.size 0 + M.states.size) := by
        gcongr; omega
  unfold Machine.cost; omega

theorem NA_le : NA P p ≤ 12 * XX P p secK secS zLen t h e := by
  have h1 := ElG.len_pwE p
  have h2 : NA P p = 2 * (pwE p).length + 2 * P.width + 2 := by
    simp only [NA, PKE.view, len_tuple2, ElGamalR.length_elt, pwE]
  simp only [XX, ElGamal.sizeX]
  omega

theorem maxL_le : maxL p ≤ XX P p secK secS zLen t h e := by
  have : maxL p ≤ (encFinset p.msgLens).length :=
    Finset.sup_le fun l hl => le_length_encFinset hl
  simp only [XX, ElGamal.sizeX]; omega

theorem TE_le : TE e ≤ XX P p secK secS zLen t h e := by
  simp only [XX, ElGamal.sizeX, TE, Cipher.cost]; omega

theorem length_lensL : (lensL p).length ≤ maxL p + 1 := by
  rw [lensL, Finset.length_sort]
  calc p.msgLens.card ≤ (Finset.range (maxL p + 1)).card :=
        Finset.card_le_card fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_maxL p hl))
    _ = maxL p + 1 := Finset.card_range _

theorem w0_le : (w0 P secK zLen).length ≤ 15 * XX P p secK secS zLen t h e := by
  have := ElG.len_pwK P secK zLen
  simp only [w0, len_tuple3, ElGamalR.length_elt, List.length_replicate, XX, ElGamal.sizeX]
  omega

end Bounds

section KitBounds

open ElGamalM ElGamalR ElGamalM.ElG

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

theorem tR_le (q : Prog 31) (B a b G : ℕ) (hG : 1 ≤ G) (hq : pcount q ≤ a * G) (hB : B ≤ b * G) :
    tR q B ≤ a * (2 * (b + a) + 5) * G ^ 2 := by
  unfold tR
  calc pcount q * (2 * (B + pcount q) + 5) ≤ (a * G) * (2 * (b * G + a * G) + 5 * G) := by
        gcongr; omega
    _ = a * (2 * (b + a) + 5) * G ^ 2 := by ring

theorem machTime_le (M : Machine) (G : ℕ) (hG : 1 ≤ G) (hc : M.cost ≤ G) :
    machTime M ≤ 24 * G ^ 2 := by
  have hT : M.time ≤ G := le_trans (by unfold Machine.cost; omega) hc
  have hk : M.tapes ≤ G := le_trans (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    ((tapes_le_cost M).trans hc)
  unfold machTime TidyRun.tidyTime TidyRun.cleanTime
  have : M.tapes * (5 * M.time + 5) ≤ G * (5 * G + 5) := Nat.mul_le_mul hk (by omega)
  nlinarith

/-- The small parameters. -/
theorem small_bounds :
    nU P p (TE e) ≤ 22 * XX P p secK secS zLen t h e ∧
      NQ p ≤ 6 * XX P p secK secS zLen t h e ∧
      lookCount (lenTbl (lensL p)) [false] ≤ 15 * XX P p secK secS zLen t h e ^ 2 := by
  have hX := one_le_XX P p secK secS zLen t h e
  have hNA := NA_le P p secK secS zLen t h e
  have hm := maxL_le P p secK secS zLen t h e
  have hT := TE_le P p secK secS zLen t h e
  have hW : P.width ≤ XX P p secK secS zLen t h e := by simp only [XX, ElGamal.sizeX]; omega
  refine ⟨by unfold nU NQ; omega, by unfold NQ; omega, ?_⟩
  have hl := length_lensL p
  have hc := lookCount_lenTbl (lensL p) (maxL p) (fun l hl => le_maxL p ((mem_lensL p l).mp hl))
  set X := XX P p secK secS zLen t h e
  have : (lensL p).length * (maxL p + 5) ≤ (X + 1) * (X + 5) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end KitBounds

section TheKit

open ElGamalM ElGamalR ElGamalM.ElG

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

/-- The constant of the kit. -/
def cK : ℕ := 3 ^ 30 * (100 + ElG.KM) ^ 2

theorem cK_eq : cK * XX P p secK secS zLen t h e ^ 8 = 3 ^ 30 * GG P p secK secS zLen t h e ^ 2 := by
  simp only [cK, GG]; ring

/-- The register bound and the program counts, in units of `GG`. -/
theorem prog_bounds (hv : P.Valid) :
    BB P p (MQ P p secK zLen t) (TE e) (w0 P secK zLen).length ≤
        64 * GG P p secK secS zLen t h e ∧
      pcount (front0 (nU P p (TE e)) (TE e) (lensL p)) ≤ 1000 * GG P p secK secS zLen t h e ∧
      pcount (ans0 (nU P p (TE e))) ≤ 1000 * GG P p secK secS zLen t h e ∧
      pcount (post1 (nU P p (TE e))) ≤ 1200 * GG P p secK secS zLen t h e ∧
      pcount (pre1 (w0 P secK zLen)) ≤ 16 * GG P p secK secS zLen t h e ∧
      NQ p ≤ 6 * GG P p secK secS zLen t h e ∧ TE e ≤ GG P p secK secS zLen t h e := by
  obtain ⟨hn, hN, hL⟩ := small_bounds P p secK secS zLen t h e
  have hXG := XX_le_GG P p secK secS zLen t h e
  have hX2 := XX2_le_GG P p secK secS zLen t h e
  have hG1 := one_le_GG P p secK secS zLen t h e
  have hc := cost_MQ_le P p secK secS zLen t h e hv
  have hT : (MQ P p secK zLen t).time ≤ GG P p secK secS zLen t h e :=
    le_trans (by unfold Machine.cost; omega) hc
  have hNA := NA_le P p secK secS zLen t h e
  have hTE := TE_le P p secK secS zLen t h e
  have hw := w0_le P p secK secS zLen t h e
  have hW : P.width ≤ XX P p secK secS zLen t h e := by simp only [XX, ElGamal.sizeX]; omega
  have hf := pcount_front0 (nU P p (TE e)) (TE e) (lensL p)
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · unfold BB; omega
  · omega
  · rw [pcount_ans0]; omega
  · rw [pcount_post1]; omega
  · rw [pre1, pcount_putW]; omega

theorem card_Hf0 : Fintype.card (Hf P p secK zLen t e 0).State =
    Fintype.card (fwdF (mc0 P p (MQ P p secK zLen t) (TE e))
      (T0 P p (MQ P p secK zLen t) (TE e) (w0 P secK zLen).length)).State := rfl
theorem card_Hf1 : Fintype.card (Hf P p secK zLen t e 1).State =
    Fintype.card (fwdF (mc1 P p (MQ P p secK zLen t) (TE e) (w0 P secK zLen))
      (T1 P p (MQ P p secK zLen t) (TE e) (w0 P secK zLen))).State := rfl
theorem time_Hf0 : (Hf P p secK zLen t e 0).time =
    T0 P p (MQ P p secK zLen t) (TE e) (w0 P secK zLen).length := rfl
theorem time_Hf1 : (Hf P p secK zLen t e 1).time =
    T1 P p (MQ P p secK zLen t) (TE e) (w0 P secK zLen) := rfl

/-- **The forwarding handler kit** of the ElGamal cipher adversary. -/
noncomputable def kit (hv : P.Valid) : FwdHandlerKit P p secK secS zLen t h e cK 8 where
  m := mS (MQ P p secK zLen t)
  Hf := Hf P p secK zLen t e
  runs := fun τ O' hO' o q s hs => runs_Hf P p secK zLen t e hv τ O' hO' o q s hs
  bound_m := by
    rw [cK_eq]
    have hc := cost_MQ_le P p secK secS zLen t h e hv
    have h3 := (tapes_le_cost (MQ P p secK zLen t)).trans hc
    have : 3 ^ mS (MQ P p secK zLen t) =
        3 ^ 30 * (3 ^ (MQ P p secK zLen t).tapes * 3 ^ (MQ P p secK zLen t).tapes) := by
      simp only [mS, mTapes, ← pow_add]; ring_nf
    rw [this, sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h3)
  bound_states := by
    intro o
    rw [cK_eq]
    obtain ⟨hB, hf, ha, hp, hpre, hN, hTE⟩ := prog_bounds P p secK secS zLen t h e hv
    have hG1 := one_le_GG P p secK secS zLen t h e
    set G := GG P p secK secS zLen t h e
    have hGG : G ≤ G ^ 2 := by nlinarith
    have h30 : 10 ^ 7 * G ^ 2 ≤ 3 ^ 30 * G ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    fin_cases o
    · show Fintype.card (Hf P p secK zLen t e 0).State ≤ _
      rw [card_Hf0, card_mc0, natCard_queryPhase]
      have s1 := size_le_pcount _ (lf_front0 (nU P p (TE e)) (TE e) (lensL p))
      have s2 := size_le_pcount _ (lf_ans0 (nU P p (TE e)))
      have s3 : (Prog.nop (0 : Fin 31)).size = 36 := rfl
      nlinarith
    · show Fintype.card (Hf P p secK zLen t e 1).State ≤ _
      rw [card_Hf1, card_mc1]
      have s1 := size_le_pcount _ (lf_post1 (nU P p (TE e)))
      have s2 : (pre1 (w0 P secK zLen)).size ≤ 60 * pcount (pre1 (w0 P secK zLen)) :=
        size_le_pcount _ (loopFree_putW _ _)
      have s3 : mov1.size = 72 := rfl
      have hm := machStates_le (MQ P p secK zLen t)
      have hc := cost_MQ_le P p secK secS zLen t h e hv
      have : (MQ P p secK zLen t).cost ^ 2 ≤ G ^ 2 := Nat.pow_le_pow_left hc 2
      nlinarith
  bound_time := by
    intro o
    rw [cK_eq]
    obtain ⟨hB, hf, ha, hp, hpre, hN, hTE⟩ := prog_bounds P p secK secS zLen t h e hv
    have hG1 := one_le_GG P p secK secS zLen t h e
    set G := GG P p secK secS zLen t h e
    have hGG : G ≤ G ^ 2 := by nlinarith
    have h30 : 10 ^ 8 * G ^ 2 ≤ 3 ^ 30 * G ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    fin_cases o
    · show (Hf P p secK zLen t e 0).time ≤ _
      rw [time_Hf0]
      have t1 := tR_le (front0 (nU P p (TE e)) (TE e) (lensL p)) _ 1000 64 G hG1 hf hB
      have t2 := tR_le (ans0 (nU P p (TE e))) _ 1000 64 G hG1 ha hB
      unfold T0 tV
      unfold tR at t1 t2
      unfold takeTime queryTime
      nlinarith
    · show (Hf P p secK zLen t e 1).time ≤ _
      rw [time_Hf1]
      have t1 := tR_le (pre1 (w0 P secK zLen)) _ 16 64 G hG1 hpre hB
      have t2 := tR_le mov1 _ 2 64 G hG1 (by have : pcount mov1 = 2 := rfl; omega) hB
      have t3 := tR_le (post1 (nU P p (TE e))) _ 1200 64 G hG1 hp hB
      have hm := machTime_le (MQ P p secK zLen t) G hG1 (cost_MQ_le P p secK secS zLen t h e hv)
      unfold T1
      nlinarith

/-- **The statement of `Foundations.ElGamalR.fwdHandlerKit_exists`.** -/
theorem fwdHandlerKit_exists' :
    ∃ c d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      Nonempty (ElGamalR.FwdHandlerKit P p secK secS zLen t h e c d) :=
  ⟨cK, 8, fun P p secK secS zLen t h e hv => ⟨kit P p secK secS zLen t h e hv⟩⟩

end TheKit

end Foundations.ElGamalFK
