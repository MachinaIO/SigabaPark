import Definitions.Def_Foundations_Impl_PRGParallel_SequentialMachines
import Definitions.Def_Foundations_MachineLoop

/-!
# The Blum–Micali composition of a PRG (Theorem 3.3) with one re-entered copy of the PRG's machine

`Def_Foundations_Impl_PRGParallel_SequentialMachines` builds the sequential composition `G'` and
the adversary `B` of Theorem 3.3 with the unrolled chain `reps` of `n` rounds, so their costs carry
`cost(g)^n`. Here the rounds are run by the **loop machine** `MLoop.loopMachine g stepM Fin N n`
of `Def_Foundations_MachineLoop` (one copy of `g`'s machine re-entered in every round), with the
same glue machines.

* `run_loop_sq`: the law of `r ≥ k` rounds from `sqW acc s k` (as `run_reps`), from
  `MLoop.run_loopMachine` with the indexed invariant "the state is `sqW acc' s' k'` with
  `k' ≤` the rounds left, on the way to the same final state".
* `seqLoopImpl`, `isSequential_seqLoopImpl`, **`cost_seqLoopImpl_le`** (`≤ seqLoopC · cost(g)^6`);
  `machBL`, `reductionLaw_machBL`, **`cost_machBL_le`** (`≤ redLoopF · cost(g)^6 · cost A`);
  **`sequential_secure_loop_of_machines`**: Theorem 3.3 with exponent `6` instead of `n`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.PRGSeq

open SigabaNeo Cslib Turing Foundations.Glue Foundations.PRGPar Foundations.Iterate

section LoopRounds

variable (p : PRG.Params) (m n accB : ℕ) (g : Impl PRG.sig) (f : List Bool → List Bool)

theorem run_block_sq_split (G : Machine) (acc s : List Bool) (k : ℕ)
    (hG : Good p m n accB acc s k) :
    (block p m n accB G).run (sqW p acc s k) =
      (G.run (encodeTuple [PRG.paramsWord p, s])).bind fun w =>
        (stepM p m n accB).run (MultiTapeTM.frame w ++
          encodeTuple [encodeTuple [acc, List.replicate k true, s]]) := by
  have hlen := length_sqW_le p m n accB acc s k hG
  rw [sqW] at hlen ⊢
  rw [block, Machine.run_andThenLin, encodeTuple_two,
    Carry.run_onFirst _ _ _ _ (by rwa [← encodeTuple_two]), PMF.bind_map]
  rfl

/-- **The rounds with the loop machine**: `r ≥ k` rounds from `sqW acc s k`, then `Fin`. -/
theorem run_loop_sq (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (Fin : Machine) (r : ℕ) (acc s : List Bool) (k : ℕ) (hG : Good p m n accB acc s k)
    (hk : k ≤ r) :
    (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepM p m n accB) Fin (stBound p n accB) r).run
        (sqW p acc s k) = Fin.run (sqW p (acc ++ seqA m f k s) (seqS m f k s) 0) := by
  set G := g.machine PRG.Alg.gen
  set A₀ := acc ++ seqA m f k s
  set S₀ := seqS m f k s
  let Inv : ℕ → List Bool → Prop := fun j x =>
    ∃ acc' s' k', Good p m n accB acc' s' k' ∧ k' ≤ j ∧ x = sqW p acc' s' k' ∧
      acc' ++ seqA m f k' s' = A₀ ∧ seqS m f k' s' = S₀
  -- one round on a state of the invariant
  have hstep : ∀ acc' s' k', Good p m n accB acc' s' k' →
      (block p m n accB G).run (sqW p acc' s' k') =
        PMF.pure (if k' = 0 then sqW p acc' s' 0
          else sqW p (acc' ++ (f s').take m) ((f s').drop m) (k' - 1)) :=
    fun acc' s' k' hG' => run_block_sq p m n accB g f hf hL hfl hL0 acc' s' k' hG'
  have hnext : ∀ j acc' s' k', Good p m n accB acc' s' k' → k' ≤ j + 1 →
      acc' ++ seqA m f k' s' = A₀ → seqS m f k' s' = S₀ →
      Inv j (if k' = 0 then sqW p acc' s' 0
          else sqW p (acc' ++ (f s').take m) ((f s').drop m) (k' - 1)) := by
    intro j acc' s' k' hG' hkj hA hS
    rcases k' with _ | k'
    · exact ⟨acc', s', 0, hG', Nat.zero_le _, rfl, hA, hS⟩
    · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      have hfs := hfl s' hG'.seed
      have hG'' : Good p m n accB (acc' ++ (f s').take m) ((f s').drop m) k' := by
        refine ⟨by simp [hfs, hL], by have := hG'.rounds; omega, ?_⟩
        have := hG'.acc
        simp only [List.length_append, List.length_take, hfs, hL]
        rw [Nat.min_eq_left (by omega)]
        nlinarith
      refine ⟨_, _, k', hG'', by omega, rfl, ?_, ?_⟩
      · rw [← hA]; simp [seqA, seqS, List.append_assoc]
      · rw [← hS]; simp [seqA, seqS]
  have hround : ∀ j x, Inv (j + 1) x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧
      ((G.run u).bind fun w => (stepM p m n accB).run (MultiTapeTM.frame w ++ rest)) =
        (block p m n accB G).run x := by
    rintro j x ⟨acc', s', k', hG', -, rfl, -, -⟩
    refine ⟨_, _, ?_, (run_block_sq_split p m n accB G acc' s' k' hG').symm⟩
    rw [sqW, Tape.Prog.encodeTuple_cons]
  have hinv : ∀ j x, Inv (j + 1) x → ∀ y ∈ ((block p m n accB G).run x).support, Inv j y := by
    rintro j x ⟨acc', s', k', hG', hkj, rfl, hA, hS⟩ y hy
    rw [hstep acc' s' k' hG', PMF.support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hnext j acc' s' k' hG' hkj hA hS
  have hkp : ∀ j x, Inv j x → kpow (block p m n accB G).run j x = PMF.pure (sqW p A₀ S₀ 0) := by
    intro j
    induction j with
    | zero =>
      rintro x ⟨acc', s', k', -, hk0, rfl, hA, hS⟩
      obtain rfl : k' = 0 := by omega
      simp only [seqA, seqS, List.append_nil] at hA hS
      rw [kpow, hA, hS]
    | succ j ih =>
      rintro x ⟨acc', s', k', hG', hkj, rfl, hA, hS⟩
      show ((block p m n accB G).run _).bind _ = _
      rw [hstep acc' s' k' hG', PMF.pure_bind]
      exact ih _ (hnext j acc' s' k' hG' hkj hA hS)
  have h0 : Inv r (sqW p acc s k) := ⟨acc, s, k, hG, hk, rfl, rfl, rfl⟩
  rw [MLoop.run_loopMachine (block p m n accB G).run Inv hround hinv (stBound p n accB) r _ h0
    (length_sqW_le p m n accB acc s k hG), hkp r _ h0, PMF.pure_bind]

end LoopRounds

section GenLoop

variable (p : PRG.Params) (m n secBits' : ℕ)

/-- **`G'` with the loop** (`L ≥ 1`). -/
noncomputable def genLM (G : Machine) : Machine :=
  (prepM p m n secBits').andThenLin
    (MLoop.loopMachine G (stepM p m n (n * m)) (finGM p m n) (stBound p n (n * m)) n)

/-- **The sequential composition of `g` with the loop.** -/
noncomputable def seqLoopImpl (g : Impl PRG.sig) : Impl PRG.sig where
  machine _ := if p.outLen = 0 then PRGPar.gen0M else genLM p m n secBits' (g.machine PRG.Alg.gen)
  deterministic a _ := by
    have hdG := g.deterministic PRG.Alg.gen rfl
    split_ifs
    · exact deterministic_fixM _ _ _
    · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
        (MLoop.deterministic_loopMachine _ _ _ hdG (deterministic_fixM _ _ _)
          (deterministic_fixM _ _ _) _ _)

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The laws of the sequential composition with the loop.** -/
theorem isSequential_seqLoopImpl (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) :
    IsSequential p m n secBits' f (seqLoopImpl p m n secBits' g) := by
  intro s hs
  unfold PRG.gen
  rw [out1_eq_map _ _ rfl]
  simp only [seqLoopImpl]
  by_cases h0 : p.outLen = 0
  · rw [if_pos h0, PRGPar.gen0M, run_fixM, PMF.pure_map]
    simp only [cut, Nat.le_zero, PRFMAC.dec1_encodeTuple_single, ite_self]
    congr 1
    have hl := length_seqF p m f hL hfl n s hs
    have hm : m = 0 := by omega
    have hs0 : p.seedLen = 0 := by omega
    exact (List.length_eq_zero_iff.mp (by rw [hl]; simp [hm, hs0])).symm
  · have hL0 : 0 < p.outLen := Nat.pos_of_ne_zero h0
    rw [if_neg h0, genLM, Machine.run_andThenLin, prepM, run_fixM_of_le _ _ (by
      rw [show (PRG.paramsWord (seqParams p m n secBits') :: [s]) =
        [PRG.paramsWord (seqParams p m n secBits'), s] from rfl, PRFMAC.length_two, hs, inBound])]
    simp only [prepF, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero, PMF.pure_bind]
    have hG : Good p m n (n * m) [] s n := ⟨hs, le_rfl, by simp⟩
    rw [run_loop_sq p m n (n * m) g f hf hL hfl hL0 (finGM p m n) n [] s n hG le_rfl]
    have hG' : Good p m n (n * m) (seqA m f n s) (seqS m f n s) 0 := by
      have hl := length_seqF p m f hL hfl n s hs
      rw [seqF_eq, List.length_append] at hl
      have hsl : (seqS m f n s).length = p.seedLen := length_seqS p m f hL hfl n s hs
      refine ⟨hsl, Nat.zero_le _, ?_⟩
      omega
    rw [finGM, run_fixM_of_le _ _ (by simpa using length_sqW_le p m n (n * m) _ _ 0 hG'),
      PMF.pure_map]
    simp [finGF, sqW, PRFMAC.dec1_encodeTuple_single, seqF_eq]

/-- The cost constant of `G'` with the loop. -/
noncomputable def seqLoopC : ℕ :=
  500000 * (prepM p m n secBits').cost *
    MLoop.loopC (stepM p m n (n * m)) (finGM p m n) (stBound p n (n * m)) n + PRGPar.gen0M.cost

/-- **The cost of `G'` with the loop**: `≤ seqLoopC · PRG.cost(g)^6`. -/
theorem cost_seqLoopImpl_le :
    PRG.cost (seqLoopImpl p m n secBits' g) ≤ seqLoopC p m n secBits' * PRG.cost g ^ 6 := by
  have ec : ∀ h : Impl PRG.sig, PRG.cost h = (h.machine PRG.Alg.gen).cost := fun _ => rfl
  rw [ec, ec]
  set G := g.machine PRG.Alg.gen
  have hX : 1 ≤ G.cost ^ 6 := Nat.one_le_pow _ _ G.one_le_cost
  simp only [seqLoopImpl]
  split_ifs
  · calc PRGPar.gen0M.cost ≤ PRGPar.gen0M.cost * G.cost ^ 6 := Nat.le_mul_of_pos_right _ hX
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold seqLoopC; omega)
  · have h1 := Machine.cost_andThenLin_le_mul (prepM p m n secBits')
      (MLoop.loopMachine G (stepM p m n (n * m)) (finGM p m n) (stBound p n (n * m)) n)
    have h2 := MLoop.cost_loopMachine_le_pow G (stepM p m n (n * m)) (finGM p m n)
      (stBound p n (n * m)) n
    calc (genLM p m n secBits' G).cost ≤ 500000 * (prepM p m n secBits').cost *
          (MLoop.loopMachine G (stepM p m n (n * m)) (finGM p m n) (stBound p n (n * m)) n).cost :=
          h1
      _ ≤ 500000 * (prepM p m n secBits').cost *
          (MLoop.loopC (stepM p m n (n * m)) (finGM p m n) (stBound p n (n * m)) n * G.cost ^ 6) := by
          gcongr
      _ = 500000 * (prepM p m n secBits').cost *
          MLoop.loopC (stepM p m n (n * m)) (finGM p m n) (stBound p n (n * m)) n * G.cost ^ 6 := by
          ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold seqLoopC; omega)

end GenLoop

section AdvLoop

variable (p : PRG.Params) (m n secBits' t : ℕ)

/-- **The preparation of `B` with the loop** (`L ≥ 1`). -/
noncomputable def preBL (G : Machine) : Machine :=
  (sampB p m n t).andThenLin (MLoop.loopMachine G (stepM p m n (n * m)) (finB p m n secBits')
    (stBound p n (n * m)) n)

/-- **The adversary `B` with the loop.** -/
noncomputable def machBL (G A : Machine) : Machine :=
  if p.outLen = 0 then (preB0 p m n secBits').andThenLin A
  else (preBL p m n secBits' t G).andThenLin A

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The law of the preparation with the loop.** -/
theorem run_preBL (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (z : List Bool) (hz : z.length = p.outLen) :
    (preBL p m n secBits' t (g.machine PRG.Alg.gen)).run (PRG.challengeWord p z) =
      (NumberKit.expSampler (2 ^ t) t).bind fun j =>
        (uniformWord (n * m)).bind fun c => (uniformWord p.seedLen).bind fun s' =>
          PMF.pure (PRG.challengeWord (seqParams p m n secBits') (embS m n f j z c s')) := by
  set R := (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepM p m n (n * m)) (finB p m n secBits')
    (stBound p n (n * m)) n).run with hR
  have hx : (PRG.challengeWord p z).length ≤ inB p := by
    rw [PRG.challengeWord, PRFMAC.length_two, hz, inB]
  have hdx : (decL (PRG.challengeWord p z)).getD 1 [] = z := by
    simp [PRG.challengeWord, decL_encodeTuple]
  rw [preBL, Machine.run_andThenLin, sampB, run_randM _ _ hx, PMF.bind_map]
  have hs1 := BitString.uniformList_bind_split t (n * m + p.seedLen)
    (fun a w' => R (initS p m n (SigabaNeo.Lattices.Algo.val a % 2 ^ t) z (w'.take (n * m))
      (w'.drop (n * m))))
  have hs2 : ∀ a, ((BitString.uniformList (n * m + p.seedLen)).bind fun w' =>
      R (initS p m n (SigabaNeo.Lattices.Algo.val a % 2 ^ t) z (w'.take (n * m))
        (w'.drop (n * m)))) =
      (BitString.uniformList (n * m)).bind fun c => (BitString.uniformList p.seedLen).bind
        fun s' => R (initS p m n (SigabaNeo.Lattices.Algo.val a % 2 ^ t) z c s') :=
    fun a => BitString.uniformList_bind_split _ _
      (fun c s' => R (initS p m n (SigabaNeo.Lattices.Algo.val a % 2 ^ t) z c s'))
  rw [show (R ∘ fun w => sampBF p m n t (PRG.challengeWord p z) w) = fun w =>
      R (initS p m n (SigabaNeo.Lattices.Algo.val (w.take t) % 2 ^ t) z
        ((w.drop t).take (n * m)) ((w.drop t).drop (n * m))) from by
    funext w; rw [Function.comp_apply, sampBF, hdx]]
  refine hs1.trans ?_
  simp only [hs2]
  have e2 : ∀ a ∈ (BitString.uniformList t).support,
      ((BitString.uniformList (n * m)).bind fun c => (BitString.uniformList p.seedLen).bind
        fun s' => R (initS p m n (SigabaNeo.Lattices.Algo.val a % 2 ^ t) z c s')) =
      (fun j => (uniformWord (n * m)).bind fun c => (uniformWord p.seedLen).bind fun s' =>
          PMF.pure (PRG.challengeWord (seqParams p m n secBits') (embS m n f j z c s')))
        (SigabaNeo.Lattices.Algo.val a % 2 ^ t) := by
    intro a _
    set j := SigabaNeo.Lattices.Algo.val a % 2 ^ t
    simp only
    apply Probability.PMF.bind_congr_on_support
    intro c hc
    have hcl := BitString.length_of_mem_support_uniformList hc
    apply Probability.PMF.bind_congr_on_support
    intro s' hs'
    have hsl := BitString.length_of_mem_support_uniformList hs'
    have hrun : ∀ acc s k, Good p m n (n * m) acc s k →
        R (sqW p acc s k) = PMF.pure (PRG.challengeWord (seqParams p m n secBits')
          (acc ++ seqF m f k s)) := by
      intro acc s k hG
      have hG' := good_final p m n f hL hfl (n * m) acc s k hG
      rw [hR, run_loop_sq p m n (n * m) g f hf hL hfl hL0 _ n acc s k hG hG.rounds, finB,
        run_fixM_of_le _ _ (length_sqW_le p m n (n * m) _ _ 0 hG'), finBF_sqW, seqF_eq,
        List.append_assoc]
    unfold initS embS
    split_ifs with hj
    · have hzd : (z.drop m).length = p.seedLen := by simp [hz, hL]
      have hacc : (c.take (j * m) ++ z.take m).length + (n - j - 1) * m ≤ n * m := by
        simp only [List.length_append, List.length_take, hcl, hz, hL]
        rw [Nat.min_eq_left (Nat.mul_le_mul_right m hj.le), Nat.min_eq_left (by omega)]
        have e : j + 1 + (n - j - 1) = n := by omega
        calc j * m + m + (n - j - 1) * m = (j + 1 + (n - j - 1)) * m := by ring
          _ ≤ n * m := by rw [e]
      rw [hrun _ _ _ ⟨hzd, by omega, hacc⟩, List.append_assoc]
    · rw [hrun _ _ _ ⟨hsl, Nat.zero_le _, by simp [hcl]⟩]
      rfl
  rw [Probability.PMF.bind_congr_on_support _ _ _ e2]
  exact LamportR.bind_coins t (2 ^ t) (fun j => (uniformWord (n * m)).bind fun c =>
    (uniformWord p.seedLen).bind fun s' =>
      PMF.pure (PRG.challengeWord (seqParams p m n secBits') (embS m n f j z c s')))

/-- **The reduction law of `B` with the loop.** -/
theorem reductionLaw_machBL (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (A : Machine) :
    ReductionLaw p m n secBits' t f A (machBL p m n secBits' t (g.machine PRG.Alg.gen) A) := by
  intro z hz
  unfold machBL
  split_ifs with h0
  · rw [Machine.run_andThenLin, preB0, run_fixM, PMF.pure_bind]
    simp only [cut, ite_self]
    unfold redLaw
    have hm : m = 0 := by omega
    have hs0 : p.seedLen = 0 := by omega
    have hin : ∀ j, ∀ c ∈ (uniformWord (n * m)).support, ∀ s' ∈ (uniformWord p.seedLen).support,
        A.run (PRG.challengeWord (seqParams p m n secBits') (embS m n f j z c s')) =
          A.run (PRG.challengeWord (seqParams p m n secBits') []) := by
      intro j c hc s' hs'
      have hcl := BitString.length_of_mem_support_uniformList hc
      have hsl := BitString.length_of_mem_support_uniformList hs'
      have hc0 : c = [] := List.length_eq_zero_iff.mp (by rw [hcl, hm]; simp)
      have hs0' : s' = [] := List.length_eq_zero_iff.mp (by rw [hsl, hs0])
      have hz0 : z = [] := List.length_eq_zero_iff.mp (by rw [hz, h0])
      have hq : ∀ k, seqF m f k [] = [] := fun k =>
        List.length_eq_zero_iff.mp (by rw [length_seqF p m f hL hfl k [] (by simp [hs0]), hm, hs0]; simp)
      subst hc0 hs0' hz0
      unfold embS
      split_ifs <;> simp [hq]
    symm
    calc _ = (NumberKit.expSampler (2 ^ t) t).bind fun _ =>
          (uniformWord (n * m)).bind fun _ => (uniformWord p.seedLen).bind fun _ =>
            A.run (PRG.challengeWord (seqParams p m n secBits') []) := by
          refine congrArg _ (funext fun j => ?_)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
          exact Probability.PMF.bind_congr_on_support _ _ _ fun s' hs' => hin j c hc s' hs'
      _ = _ := by simp only [PMF.bind_const]
  · have hL0 : 0 < p.outLen := Nat.pos_of_ne_zero h0
    rw [Machine.run_andThenLin, run_preBL p m n secBits' t g f hf hL hfl hL0 z hz, redLaw]
    simp only [PMF.bind_bind, PMF.pure_bind]

/-- **The cost factor of the reduction with the loop**: depends only on `p, m, n, λ', t`. -/
noncomputable def redLoopF : ℕ :=
  500000 * (500000 * (sampB p m n t).cost *
    MLoop.loopC (stepM p m n (n * m)) (finB p m n secBits') (stBound p n (n * m)) n) +
    500000 * (preB0 p m n secBits').cost

/-- **The cost of `B` with the loop**: `≤ redLoopF · cost(G)^6 · cost A`. -/
theorem cost_machBL_le (G A : Machine) :
    (machBL p m n secBits' t G A).cost ≤ redLoopF p m n secBits' t * G.cost ^ 6 * A.cost := by
  have hX : 1 ≤ G.cost ^ 6 := Nat.one_le_pow _ _ G.one_le_cost
  have hA := A.one_le_cost
  unfold machBL
  split_ifs
  · have h1 := Machine.cost_andThenLin_le_mul (preB0 p m n secBits') A
    calc _ ≤ 500000 * (preB0 p m n secBits').cost * A.cost := h1
      _ ≤ 500000 * (preB0 p m n secBits').cost * G.cost ^ 6 * A.cost :=
          Nat.mul_le_mul_right A.cost (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ _ := by gcongr; unfold redLoopF; omega
  · have h1 := Machine.cost_andThenLin_le_mul (preBL p m n secBits' t G) A
    have h2 := Machine.cost_andThenLin_le_mul (sampB p m n t)
      (MLoop.loopMachine G (stepM p m n (n * m)) (finB p m n secBits') (stBound p n (n * m)) n)
    have h3 := MLoop.cost_loopMachine_le_pow G (stepM p m n (n * m)) (finB p m n secBits')
      (stBound p n (n * m)) n
    calc _ ≤ 500000 * (preBL p m n secBits' t G).cost * A.cost := h1
      _ ≤ 500000 * (500000 * (sampB p m n t).cost * (MLoop.loopC (stepM p m n (n * m))
            (finB p m n secBits') (stBound p n (n * m)) n * G.cost ^ 6)) * A.cost := by
          gcongr
          exact h2.trans (by gcongr)
      _ = 500000 * (500000 * (sampB p m n t).cost * MLoop.loopC (stepM p m n (n * m))
            (finB p m n secBits') (stBound p n (n * m)) n) * G.cost ^ 6 * A.cost := by ring
      _ ≤ _ := by gcongr; unfold redLoopF; omega

end AdvLoop

/-- **Theorem 3.3 with the loop machines**: the cost exponent of `g` is `6`, independent of `n`. -/
theorem sequential_secure_loop_of_machines (p : PRG.Params) (m n t secBits' : ℕ)
    (hL : p.outLen = m + p.seedLen) (hn : n ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), Computes p g f →
      PRG.WellFormed p g →
      ∃ g' : Impl PRG.sig,
        IsSequential p m n secBits' f g' ∧
        PRG.cost g' ≤ C * PRG.cost g ^ 6 ∧
        PRG.WellFormed (seqParams p m n secBits') g' ∧
        (PRG.Secure p g →
          (2 : ℝ) ^ secBits' * (2 ^ (2 * t) * ((F * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
          PRG.Secure (seqParams p m n secBits') g') := by
  refine ⟨seqLoopC p m n secBits', redLoopF p m n secBits' t, fun g f hf hw => ?_⟩
  have hfl := length_of_wellFormed hf hw
  have hP := isSequential_seqLoopImpl p m n secBits' g f hf hL hfl
  refine ⟨seqLoopImpl p m n secBits' g, hP, cost_seqLoopImpl_le p m n secBits' g,
    wellFormed_seq p m n secBits' f hL hfl _ hP, fun hsec hpar => ?_⟩
  exact secure_of_reductionLaw p m n secBits' t (redLoopF p m n secBits' t * PRG.cost g ^ 6) hn hL
    g f hf hfl hsec _ hP (fun A => ⟨machBL p m n secBits' t (g.machine PRG.Alg.gen) A,
      reductionLaw_machBL p m n secBits' t g f hf hL hfl A,
      cost_machBL_le p m n secBits' t (g.machine PRG.Alg.gen) A⟩) hpar

end Foundations.PRGSeq
