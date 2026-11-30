import Definitions.Def_Foundations_Impl_CBC

/-!
# CBC mode with a random IV: the games of Theorem 5.4 for any oracle program

Boneh–Shoup (v0.6), Section 5.4.3, proof of Theorem 5.4 (pp. 195–199). For any oracle program
`P` (the CPA adversary's program, making at most `T` queries) and messages of at most `ℓ` blocks,
with `Ps b` the program `P` whose CBC queries of Experiment `b` are substituted by the typed
program `qprog` (`ProbOracleComp.simulate`):

* `perm_fun_le` (**the switching lemma, Theorem 4.4**): running `Ps b` against `σ ←R Perms[X]` or
  `f ←R Funs[X, X]` changes the probability of outputting `1` by at most `C(Tℓ, 2) / 2^n`; `Ps b`
  makes at most `Tℓ` block queries (`isQueryBounded_Ps`), and its private coins are fixed
  (`ProbOracleComp.fixCoins`) before cslib-frontier's
  `RandomPermutation.abs_sub_uniformPerm_uniformFunc_le` applies.
* `fun_eq_lazy` (**Games 1 = 2**): the random function is the lazily sampled table `lazyF`
  (`RandomOracle.interpret_prob_eq_memoize`).
* `lazy_fresh_le` (**Games 2 and 3, the Difference Lemma**): `lazyF` and the fresh answers `freshF`
  are identical until a query point repeats (`identicalUntilBad_lazy_fresh`).
* `fresh_bad_le` (**(5.28)**): against fresh answers, a repeated query point (the event `Z`) has
  probability at most `(Tℓ · ℓ + C(Tℓ, 2)) / 2^n`: the inputs `c[j] ⊕ m[j]` of one query are
  uniform since `c[j]` is the IV or a fresh answer (`badChain_le`), and cslib-frontier's
  `toOuterMeasure_bad_choose_two_cost_le` sums the queries (each costs `ℓ` blocks).
* `fresh_indep` (**(5.29)**): against fresh answers the ciphertext of a query `(m₀, m₁)` is a
  uniform word of `(v + 1) · n` bits, so the output does not depend on `b`.
* `perm_diff_le`: hence `|Pr[Ps false → 1] − Pr[Ps true → 1]| ≤ 2 (2 C(Tℓ, 2) + Tℓ²) / 2^n`
  against a random permutation.
-/

namespace Foundations.CBC

open SigabaNeo Cslib OTP
open scoped ENNReal

/-! ### Lazy and fresh answers are identical until a repeated point -/

/-- The state of the lazy and fresh answers: the table and the repetition flag. -/
abbrev FS (n : ℕ) : Type := List (Blk n × Blk n) × Bool

theorem lazyF_map_fst {n : ℕ} (x : Blk n) (s : FS n) :
    (lazyF x s).map (fun r => (r.1, r.2.1)) =
      memoize (fun _ => Probability.PMF.uniformOfFintype (Blk n)) x s.1 := by
  unfold lazyF
  cases h : s.1.lookup x with
  | some y =>
    rw [memoize_of_some _ _ _ _ h]
    simp only [PMF.pure_map, Probability.PMF.monad_pure_eq_pure]
  | none =>
    rw [memoize_of_none _ _ _ h]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]

theorem identicalUntilBad_lazy_fresh (n : ℕ) :
    ProbOracleComp.IdenticalUntilBad (lazyF (n := n)) freshF (fun s : FS n => s.2 = true) := by
  refine OracleComp.IdenticalUntilBad.probOracleComp ⟨?_, ?_, ?_⟩
  · intro x s hs a s' hs'
    have hs0 : s.2 = false := by simpa using hs
    unfold lazyF freshF
    cases h : s.1.lookup x with
    | some y =>
      have hmem : x ∈ s.1.map Prod.fst := (CTR.lookup_isSome x s.1).mp (by rw [h]; rfl)
      have z : ∀ μ : PMF (Blk n × FS n), (∀ y ∈ μ.support, y.2.2 = true) → μ (a, s') = 0 :=
        fun μ hμ => (PMF.apply_eq_zero_iff _ _).mpr fun hm => hs' (hμ _ hm)
      simp only
      rw [z, z]
      · intro y hy
        obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        simp [hmem]
      · intro y hy
        rw [PMF.mem_support_pure_iff] at hy
        rw [hy]
    | none =>
      have hmem : x ∉ s.1.map Prod.fst := fun hm => by
        have := (CTR.lookup_isSome x s.1).mpr hm
        rw [h] at this
        exact absurd this (by simp)
      simp [hmem]
  · intro x s hs y hy
    unfold lazyF at hy
    split at hy
    · rw [PMF.mem_support_pure_iff] at hy; rw [hy]
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact hs
  · intro x s hs y hy
    unfold freshF at hy
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    simp [show s.2 = true from hs]

/-! ### Query bounds -/

theorem isCostBounded_scale {ι : Type} {spec : ι → Type} {α : Type} {cost : ι → ℕ} (c : ℕ)
    {prog : OracleComp spec α} {k : ℕ} (h : OracleComp.IsCostBounded cost prog k) :
    OracleComp.IsCostBounded (fun q => c * cost q) prog (c * k) := by
  induction h with
  | pure a k => exact .pure a _
  | liftBind q cont k _ ih =>
    rw [mul_add]
    exact .liftBind q cont (c * k) ih

theorem isQueryBounded_chainQ {n : ℕ} : ∀ (ms : List (Blk n)) (c : Blk n),
    (chainQ c ms).IsQueryBounded ms.length
  | [], c => OracleComp.IsCostBounded.pure _ _
  | m :: ms, c => by
    simp only [chainQ]
    refine OracleComp.IsCostBounded.mono
      (OracleComp.IsCostBounded.bind (m := ms.length)
        (OracleComp.IsCostBounded.query (Sum.inr (c + m))) fun u => ?_) (by simp only [Sum.elim_inr, List.length_cons]; omega)
    rw [OracleComp.isCostBounded_map_iff]
    exact isQueryBounded_chainQ ms u

theorem isQueryBounded_qprog (p : Cipher.Params) (n ℓ : ℕ) (b : Bool)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg ≤ ℓ) (q : Fin 1 × List Bool) :
    (qprog p n b q).IsQueryBounded ℓ := by
  unfold qprog
  rcases hq : CPACipher.lorPair p b q.2 with _ | msg
  · exact OracleComp.IsCostBounded.pure _ _
  · simp only
    refine OracleComp.IsCostBounded.mono (OracleComp.IsCostBounded.bind
      (ProbOracleComp.isCostBounded_sample _ _) fun iv => ?_) (n := 0 + CTR.blocks n msg) ?_
    · rw [OracleComp.isCostBounded_map_iff, ← length_toBlocks]
      exact isQueryBounded_chainQ _ iv
    · have := hv msg (CTR.isMsg_of_lorPair hq); omega

/-- The program `P` with the CBC queries of Experiment `b` substituted by block queries. -/
noncomputable def Ps (p : Cipher.Params) (n : ℕ) (b : Bool) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) :
    ProbOracleComp (fun _ : Blk n => Blk n) α :=
  ProbOracleComp.simulate (qprog p n b) P

theorem costBounded_of_queryBounded {α : Type}
    {P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α} {T : ℕ} (ℓ : ℕ)
    (hT : P.IsQueryBounded T) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => ℓ)) P (ℓ * T) := by
  have h := isCostBounded_scale ℓ hT
  have e : (fun q => ℓ * (Sum.elim (fun _ => 0) (fun _ => 1) q : ℕ)) =
      (Sum.elim (fun _ => 0) (fun _ => ℓ) : ℕ ⊕ (Fin 1 × List Bool) → ℕ) := by
    funext q; cases q <;> simp
  rwa [e] at h

theorem isQueryBounded_Ps (p : Cipher.Params) (n ℓ : ℕ) (b : Bool)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg ≤ ℓ) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) {T : ℕ}
    (hT : P.IsQueryBounded T) : (Ps p n b P).IsQueryBounded (ℓ * T) :=
  ProbOracleComp.isCostBounded_simulate (cost := fun _ => ℓ) (cost' := fun _ => 1)
    (isQueryBounded_qprog p n ℓ b hv) (costBounded_of_queryBounded ℓ hT)

/-! ### The CBC challenger of a fixed function -/

/-- The run of `P` against the CBC challenger of the fixed function `h` is the run of `Ps` against
`h`. -/
theorem runWith_cpaOracle_applyFun (p : Cipher.Params) (n : ℕ) (b : Bool) (h : Blk n → Blk n)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg * n = msg.length) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) :
    ProbOracleComp.runWith (CPACipher.cpaOracle p (encLaw n (PRF.applyFun h)) b) P () =
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (h q))
        (Ps p n b P)).map (fun x => (x, ())) := by
  have e : CPACipher.cpaOracle p (encLaw n (PRF.applyFun h)) b =
      fun q => ProbOracleComp.runWith (CTR.roF h) (qprog p n b q) := by
    funext q u
    exact cpaOracle_applyFun p n b h hmsg q u
  rw [e, Ps, ProbOracleComp.simulate, ← ProbOracleComp.runWith_interpret_sumHandler]
  exact ProbOracleComp.runWith_readOnly (fun q _ => PMF.pure (h q)) _ ()

/-! ### The games against a random permutation and a random function -/

/-- `P` (Experiment `b`) against `σ ←R Perms[{0,1}^n]`. -/
noncomputable def gPerm (p : Cipher.Params) (n : ℕ) (b : Bool) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) : PMF α :=
  (Probability.PMF.uniformOfFintype (BlockCipher.Perms n)).bind fun σ =>
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (σ q))
      (Ps p n b P)

/-- `P` (Experiment `b`) against `f ←R Funs[{0,1}^n, {0,1}^n]`. -/
noncomputable def gFun (p : Cipher.Params) (n : ℕ) (b : Bool) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) : PMF α :=
  (Probability.PMF.uniformOfFintype (PRF.Funs n n)).bind fun f =>
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
      (Ps p n b P)

/-- **The switching lemma** (Theorem 4.4) for the substituted program. -/
theorem perm_fun_le (p : Cipher.Params) (n : ℕ) (b : Bool)
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (List Bool)) {K : ℕ}
    (hK : (Ps p n b P).IsQueryBounded K) :
    |((gPerm p n b P) [true]).toReal - ((gFun p n b P) [true]).toReal| ≤
      (K.choose 2 : ℝ) / 2 ^ n := by
  rw [gPerm, gFun, ProbOracleComp.table_bind_interpret_eq_coinLaw_bind,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind]
  refine PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity) fun ω => ?_
  have h := RandomPermutation.abs_sub_uniformPerm_uniformFunc_le
    (ProbOracleComp.isQueryBounded_fixCoins hK ω) PMF.pure [true]
  simp only [PMF.bind_pure] at h
  have hc : (Fintype.card (Blk n) : ℝ) = 2 ^ n := by simp
  rw [hc, ← div_eq_mul_inv] at h
  exact h

/-- The lazily sampled random function with its repetition flag, on block programs. -/
theorem fun_eq_lazy (p : Cipher.Params) (n : ℕ) (b : Bool) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) :
    gFun p n b P = (ProbOracleComp.runWith lazyF (Ps p n b P) ([], false)).map Prod.fst := by
  rw [gFun, ← Probability.PMF.pi_uniformOfFintype]
  have h2 := RandomOracle.interpret_prob_eq_memoize
    (fun _ : Blk n => Probability.PMF.uniformOfFintype (Blk n)) (Ps p n b P)
  simp only [Probability.PMF.monad_bind_eq_bind] at h2
  have h3 : (Probability.PMF.pi fun _ : Blk n => Probability.PMF.uniformOfFintype (Blk n)).bind
      (fun f => OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q)) (Ps p n b P)) =
      PMF.map Prod.fst (ProbOracleComp.runWith
        (memoize fun _ : Blk n => Probability.PMF.uniformOfFintype (Blk n)) (Ps p n b P) []) := h2
  rw [h3]
  have h4 := ProbOracleComp.runWith_map_state (lazyF (n := n))
    (memoize fun _ : Blk n => Probability.PMF.uniformOfFintype (Blk n)) (fun s => s.1)
    (fun q s => lazyF_map_fst q s) (Ps p n b P) ([], false)
  rw [← h4, PMF.map_comp]
  rfl

/-- **The Difference Lemma** for lazy and fresh answers. -/
theorem lazy_fresh_le (p : Cipher.Params) (n : ℕ) (b : Bool)
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (List Bool)) :
    |(((ProbOracleComp.runWith lazyF (Ps p n b P) ([], false)).map Prod.fst) [true]).toReal -
        (((ProbOracleComp.runWith freshF (Ps p n b P) ([], false)).map Prod.fst) [true]).toReal| ≤
      ((ProbOracleComp.runWith freshF (Ps p n b P) ([], false)).toOuterMeasure
        {x | x.2.2 = true}).toReal := by
  have hI := identicalUntilBad_lazy_fresh n
  have h1 := hI.abs_sub_le (Ps p n b P) ([], false) (fun x => PMF.pure x.1) [true]
  rw [hI.bad_eq] at h1
  have e : ∀ μ : PMF (List Bool × FS n), μ.bind (fun x => PMF.pure x.1) = μ.map Prod.fst :=
    fun μ => PMF.bind_pure_comp _ _
  rw [e, e] at h1
  exact h1

/-! ### Fresh answers, query by query -/

/-- One CBC query against fresh answers. -/
noncomputable def freshQ (p : Cipher.Params) (n : ℕ) (b : Bool) (q : Fin 1 × List Bool) :
    StateT (FS n) PMF (List Bool) :=
  fun s => ProbOracleComp.runWith freshF (qprog p n b q) s

theorem runWith_freshF_Ps (p : Cipher.Params) (n : ℕ) (b : Bool) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) (s : FS n) :
    ProbOracleComp.runWith freshF (Ps p n b P) s =
      ProbOracleComp.runWith (freshQ p n b) P s := by
  rw [Ps, ProbOracleComp.simulate, ProbOracleComp.runWith_interpret_sumHandler]
  rfl

theorem freshQ_some (p : Cipher.Params) (n : ℕ) (b : Bool) (q : Fin 1 × List Bool)
    (msg : List Bool) (hq : CPACipher.lorPair p b q.2 = some msg) (s : FS n) :
    freshQ p n b q s =
      ((Probability.PMF.uniformOfFintype (Blk n)).bind fun iv =>
        (CTR.blocksU n (toBlocks n msg).length).map (iv, ·)).map fun r =>
          (cw r.1 r.2, (cbcCache s.1 r.1 (toBlocks n msg) r.2,
            s.2 || cbcFlag s.1 r.1 (toBlocks n msg) r.2)) := by
  unfold freshQ qprog
  rw [hq]
  simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map,
    ProbComp.eval_uniform, runWith_freshF_chainQ, PMF.map_bind, PMF.map_comp]
  rfl

theorem freshQ_none (p : Cipher.Params) (n : ℕ) (b : Bool) (q : Fin 1 × List Bool)
    (hq : CPACipher.lorPair p b q.2 = none) (s : FS n) : freshQ p n b q s = PMF.pure ([], s) := by
  unfold freshQ qprog
  rw [hq]
  simp

theorem length_of_mem_iv_blocksU {n v : ℕ} {r : Blk n × List (Blk n)}
    (hr : r ∈ ((Probability.PMF.uniformOfFintype (Blk n)).bind fun iv =>
      (CTR.blocksU n v).map (iv, ·)).support) : r.2.length = v := by
  obtain ⟨iv, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
  obtain ⟨us, hus, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact CTR.length_of_mem_blocksU n v us hus

/-- **The repetition bound (5.28)**: against fresh answers, a program whose queries cost at most
`K` blocks in all (at most `ℓ` each) repeats a block query point with probability at most
`(K ℓ + C(K, 2)) / 2^n`. -/
theorem fresh_bad_le (p : Cipher.Params) (n ℓ : ℕ) (b : Bool)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg ≤ ℓ) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) {K : ℕ}
    (hK : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => ℓ)) P K) :
    (ProbOracleComp.runWith (freshQ p n b) P ([], false)).toOuterMeasure {x | x.2.2 = true} ≤
      ((K * ℓ + K.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have key := ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le (handler := freshQ p n b)
    (bad := fun s : FS n => s.2 = true) (fun _ => ℓ) (fun _ => 0) (fun s => s.1.length + ℓ)
    ((2 : ℝ≥0∞) ^ n)⁻¹ (fun q s hs => ?_) (fun q s hs x hx _ => ?_) hK
    (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) P)
    (s := ([], false)) (by simp)
  · refine key.trans (le_of_eq ?_)
    simp only [List.length_nil, zero_add, mul_zero, add_zero]
  · have hs0 : s.2 = false := by simpa using hs
    rcases hq : CPACipher.lorPair p b q.2 with _ | msg
    · rw [freshQ_none p n b q hq]
      refine (le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_)).trans zero_le
      refine Set.disjoint_left.mpr fun y hy hbad => ?_
      rw [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp [hs0] at hbad
    · rw [freshQ_some p n b q msg hq, PMF.toOuterMeasure_map_apply]
      have hvm : (toBlocks n msg).length ≤ ℓ := by
        rw [length_toBlocks]; exact hv msg (CTR.isMsg_of_lorPair hq)
      refine le_trans (PMF.toOuterMeasure_mono _ ?_) ((badChain_le (toBlocks n msg)
        (s.1.map Prod.fst)).trans ?_)
      · rintro ⟨iv, us⟩ ⟨hflag, hr⟩
        have hl := length_of_mem_iv_blocksU hr
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hs0, Bool.false_or] at hflag
        exact not_goodChain_of_cbcFlag s.1 iv _ us hl hflag
      · rw [List.length_map]
        gcongr
  · rcases hq : CPACipher.lorPair p b q.2 with _ | msg
    · rw [freshQ_none p n b q hq, PMF.mem_support_pure_iff] at hx
      subst hx; simp
    · rw [freshQ_some p n b q msg hq] at hx
      obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      have hl := length_of_mem_iv_blocksU hr
      have hvm : (toBlocks n msg).length ≤ ℓ := by
        rw [length_toBlocks]; exact hv msg (CTR.isMsg_of_lorPair hq)
      simp only [length_cbcCache _ _ _ _ hl]
      omega

/-- Fresh answers seen without their table: a uniform IV and uniform blocks. -/
noncomputable def freshU (p : Cipher.Params) (n : ℕ) (b : Bool) (q : Fin 1 × List Bool) :
    StateT Unit PMF (List Bool) := fun _ =>
  match (CPACipher.lorPair p b q.2).map List.length with
  | none => PMF.pure ([], ())
  | some L => ((Probability.PMF.uniformOfFintype (Blk n)).bind fun iv =>
      (CTR.blocksU n (L / n)).map (iv, ·)).map fun r => (cw r.1 r.2, ())

theorem freshQ_map (p : Cipher.Params) (n : ℕ) (b : Bool) (q : Fin 1 × List Bool) (s : FS n) :
    (freshQ p n b q s).map (fun x => match x with | (a, _) => (a, ())) = freshU p n b q () := by
  unfold freshU
  rcases hq : CPACipher.lorPair p b q.2 with _ | msg
  · rw [freshQ_none p n b q hq]; simp
  · rw [freshQ_some p n b q msg hq, PMF.map_comp]
    simp only [Option.map_some, length_toBlocks, CTR.blocks]
    rfl

theorem freshU_indep (p : Cipher.Params) (n : ℕ) : freshU p n false = freshU p n true := by
  funext q s
  unfold freshU
  rw [CTR.lorPair_map_length]

/-- **(5.29)**: against fresh answers, the output does not depend on `b`. -/
theorem fresh_indep (p : Cipher.Params) (n : ℕ) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) :
    (ProbOracleComp.runWith freshF (Ps p n false P) ([], false)).map Prod.fst =
      (ProbOracleComp.runWith freshF (Ps p n true P) ([], false)).map Prod.fst := by
  have e : ∀ b, (ProbOracleComp.runWith freshF (Ps p n b P) ([], false)).map Prod.fst =
      (ProbOracleComp.runWith (freshU p n b) P ()).map Prod.fst := by
    intro b
    rw [runWith_freshF_Ps, ← ProbOracleComp.runWith_map_state (freshQ p n b) (freshU p n b)
      (fun _ => ()) (fun q s => freshQ_map p n b q s) P ([], false), PMF.map_comp]
    rfl
  rw [e, e, freshU_indep]

/-! ### Theorem 5.4 against a random permutation -/

theorem toReal_bound (K ℓ n : ℕ) (μ : ℝ≥0∞)
    (h : μ ≤ ((K * ℓ + K.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) :
    μ.toReal ≤ ((K * ℓ + K.choose 2 : ℕ) : ℝ) / 2 ^ n := by
  have hne : ((K * ℓ + K.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero))
  refine (ENNReal.toReal_mono hne h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, div_eq_mul_inv]

/-- **Games 1–3 of Theorem 5.4 against a random permutation**: a program making at most `T`
queries, with messages of at most `ℓ` blocks of `n` bits, outputs `1` in the two experiments
against `σ ←R Perms[{0,1}^n]` with probabilities that differ by at most
`2 · (2 C(Tℓ, 2) + Tℓ · ℓ) / 2^n` (at most `2 (T²ℓ² + Tℓ²) / N`). -/
theorem perm_diff_le (p : Cipher.Params) (n ℓ : ℕ)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg ≤ ℓ)
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (List Bool)) {T : ℕ}
    (hT : P.IsQueryBounded T) :
    |((gPerm p n false P) [true]).toReal - ((gPerm p n true P) [true]).toReal| ≤
      2 * (((ℓ * T).choose 2 * 2 + ℓ * T * ℓ : ℕ) / 2 ^ n : ℝ) := by
  have hb : ∀ b, |((gPerm p n b P) [true]).toReal -
      (((ProbOracleComp.runWith freshF (Ps p n b P) ([], false)).map Prod.fst) [true]).toReal| ≤
      (((ℓ * T).choose 2 * 2 + ℓ * T * ℓ : ℕ) / 2 ^ n : ℝ) := by
    intro b
    have h1 := perm_fun_le p n b P (isQueryBounded_Ps p n ℓ b hv P hT)
    have h2 := lazy_fresh_le p n b P
    rw [← fun_eq_lazy] at h2
    have h3 : ((ProbOracleComp.runWith freshF (Ps p n b P) ([], false)).toOuterMeasure
        {x | x.2.2 = true}).toReal ≤ ((ℓ * T * ℓ + (ℓ * T).choose 2 : ℕ) : ℝ) / 2 ^ n := by
      rw [runWith_freshF_Ps]
      exact toReal_bound _ _ _ _ (fresh_bad_le p n ℓ b hv P (costBounded_of_queryBounded ℓ hT))
    have e : (((ℓ * T).choose 2 * 2 + ℓ * T * ℓ : ℕ) / 2 ^ n : ℝ) =
        ((ℓ * T).choose 2 : ℝ) / 2 ^ n + ((ℓ * T * ℓ + (ℓ * T).choose 2 : ℕ) : ℝ) / 2 ^ n := by
      push_cast; ring
    rw [e]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3]
  have h0 := hb false
  have h1 := hb true
  rw [fresh_indep] at h0
  rw [abs_le] at h0 h1 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

end Foundations.CBC
