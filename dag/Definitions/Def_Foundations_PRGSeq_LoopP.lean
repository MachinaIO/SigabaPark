import Definitions.Def_Foundations_PRGSeq_SampleP

/-! # Sequential PRG composition with explicit polynomial glue
The composition and the hybrid reduction each re-enter a single copy of the base generator.
The comparison with the original round kernel is confined to the proof of the loop invariant.
-/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Foundations.PRGSeqP
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Foundations.Glue Foundations.Iterate PRGSeq GlueP
open PRGPar (Computes)
section LoopRounds
variable (p : PRG.Params) (m n secBits' : ℕ) (g : Impl PRG.sig) (f : List Bool → List Bool)

theorem run_loopP (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (Fin : Machine) (r : ℕ) (acc s : List Bool) (k : ℕ) (hG : Good p m n (n*m) acc s k)
    (hk : k ≤ r) :
    (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepMP p m n secBits') Fin (stBound p n (n*m)) r).run
        (sqW p acc s k) = Fin.run (sqW p (acc ++ seqA m f k s) (seqS m f k s) 0) := by
  set G := g.machine PRG.Alg.gen
  set A₀ := acc ++ seqA m f k s
  set S₀ := seqS m f k s
  let Inv : ℕ → List Bool → Prop := fun j x =>
    ∃ acc' s' k', Good p m n (n*m) acc' s' k' ∧ k' ≤ j ∧ x = sqW p acc' s' k' ∧
      acc' ++ seqA m f k' s' = A₀ ∧ seqS m f k' s' = S₀
  -- one round on a state of the invariant
  have hstep : ∀ acc' s' k', Good p m n (n*m) acc' s' k' →
      (block p m n (n*m) G).run (sqW p acc' s' k') =
        PMF.pure (if k' = 0 then sqW p acc' s' 0
          else sqW p (acc' ++ (f s').take m) ((f s').drop m) (k' - 1)) :=
    fun acc' s' k' hG' => run_block_sq p m n (n*m) g f hf hL hfl hL0 acc' s' k' hG'
  have hnext : ∀ j acc' s' k', Good p m n (n*m) acc' s' k' → k' ≤ j + 1 →
      acc' ++ seqA m f k' s' = A₀ → seqS m f k' s' = S₀ →
      Inv j (if k' = 0 then sqW p acc' s' 0
          else sqW p (acc' ++ (f s').take m) ((f s').drop m) (k' - 1)) := by
    intro j acc' s' k' hG' hkj hA hS
    rcases k' with _ | k'
    · exact ⟨acc', s', 0, hG', Nat.zero_le _, rfl, hA, hS⟩
    · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      have hfs := hfl s' hG'.seed
      have hG'' : Good p m n (n*m) (acc' ++ (f s').take m) ((f s').drop m) k' := by
        refine ⟨by simp [hfs, hL], by have := hG'.rounds; omega, ?_⟩
        have := hG'.acc
        simp only [List.length_append, List.length_take, hfs, hL]
        rw [Nat.min_eq_left (by omega)]
        nlinarith
      refine ⟨_, _, k', hG'', by omega, rfl, ?_, ?_⟩
      · rw [← hA]; simp [seqA, seqS, List.append_assoc]
      · rw [← hS]; simp [seqA, seqS]
  have hround : ∀ j x, Inv (j + 1) x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧
      ((G.run u).bind fun w => (stepMP p m n secBits').run (MultiTapeTM.frame w ++ rest)) =
        (block p m n (n*m) G).run x := by
    rintro j x ⟨acc', s', k', hG', -, rfl, -, -⟩
    refine ⟨encodeTuple [PRG.paramsWord p,s'],encodeTuple [encodeTuple [acc',List.replicate k' true,s']], ?_, ?_⟩
    · rw [sqW,Tape.Prog.encodeTuple_cons]
    · rw [hstep _ _ _ hG']
      rw [← PMF.bind_const ((g.machine PRG.Alg.gen).run (encodeTuple [PRG.paramsWord p,s']))
        (PMF.pure (if k' = 0 then sqW p acc' s' 0 else sqW p (acc' ++ (f s').take m) ((f s').drop m) (k'-1)))]
      apply Probability.PMF.bind_congr_on_support
      intro w hw
      rw [PRGPar.out_g p g f hf hfl hL0 s' hG'.seed w hw, ← encodeTuple_two]
      exact run_stepMP p m n secBits' acc' s' (f s') k'
        (by have := hG'.acc; omega) hG'.seed (hfl _ hG'.seed) hG'.rounds
  have hinv : ∀ j x, Inv (j + 1) x → ∀ y ∈ ((block p m n (n*m) G).run x).support, Inv j y := by
    rintro j x ⟨acc', s', k', hG', hkj, rfl, hA, hS⟩ y hy
    rw [hstep acc' s' k' hG', PMF.support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hnext j acc' s' k' hG' hkj hA hS
  have hkp : ∀ j x, Inv j x → kpow (block p m n (n*m) G).run j x = PMF.pure (sqW p A₀ S₀ 0) := by
    intro j
    induction j with
    | zero =>
      rintro x ⟨acc', s', k', -, hk0, rfl, hA, hS⟩
      obtain rfl : k' = 0 := by omega
      simp only [seqA, seqS, List.append_nil] at hA hS
      rw [kpow, hA, hS]
    | succ j ih =>
      rintro x ⟨acc', s', k', hG', hkj, rfl, hA, hS⟩
      show ((block p m n (n*m) G).run _).bind _ = _
      rw [hstep acc' s' k' hG', PMF.pure_bind]
      exact ih _ (hnext j acc' s' k' hG' hkj hA hS)
  have h0 : Inv r (sqW p acc s k) := ⟨acc, s, k, hG, hk, rfl, rfl, rfl⟩
  rw [MLoop.run_loopMachine (block p m n (n*m) G).run Inv hround hinv (stBound p n (n*m)) r _ h0
    (length_sqW_le p m n (n*m) acc s k hG), hkp r _ h0, PMF.pure_bind]

end LoopRounds

section GenLoop

variable (p : PRG.Params) (m n secBits' : ℕ)

/-- **`G'` with the loop** (`L ≥ 1`). -/
noncomputable def genLMP (G : Machine) : Machine :=
  (prepMP p m n secBits').andThenLin
    (MLoop.loopMachine G (stepMP p m n secBits') (finalMP p m n secBits' false) (stBound p n (n * m)) n)

/-- **The sequential composition of `g` with the loop.** -/
noncomputable def seqLoopImplP (g : Impl PRG.sig) : Impl PRG.sig where
  machine _ := if p.outLen = 0 then (wordMP (encodeTuple [[]])) else genLMP p m n secBits' (g.machine PRG.Alg.gen)
  deterministic a _ := by
    have hdG := g.deterministic PRG.Alg.gen rfl
    split_ifs
    · exact deterministic_boundedM _ (coinFree_putW _ _) _
    · exact Carry.deterministic_andThenLin _ _ (deterministic_mach (cf_prepQ ..) _)
        (MLoop.deterministic_loopMachine _ _ _ hdG (deterministic_mach (cf_stepQ ..) _)
          (deterministic_mach (cf_finalQ ..) _) _ _)

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The laws of the sequential composition with the loop.** -/
theorem isSequential_seqLoopImplP (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) :
    IsSequential p m n secBits' f (seqLoopImplP p m n secBits' g) := by
  intro s hs
  unfold PRG.gen
  rw [out1_eq_map _ _ rfl]
  simp only [seqLoopImplP]
  by_cases h0 : p.outLen = 0
  · rw [if_pos h0, run_wordMP, PMF.pure_map]
    simp only [cut, Nat.le_zero, PRFMAC.dec1_encodeTuple_single, ite_self]
    congr 1
    have hl := length_seqF p m f hL hfl n s hs
    have hm : m = 0 := by omega
    have hs0 : p.seedLen = 0 := by omega
    exact (List.length_eq_zero_iff.mp (by rw [hl]; simp [hm, hs0])).symm
  · have hL0 : 0 < p.outLen := Nat.pos_of_ne_zero h0
    have hp := run_prepMP p m n secBits' s hs
    unfold PRG.challengeWord at hp
    rw [if_neg h0, genLMP, Machine.run_andThenLin, hp, PMF.pure_bind]
    have hG : Good p m n (n * m) [] s n := ⟨hs, le_rfl, by simp⟩
    rw [run_loopP p m n secBits' g f hf hL hfl hL0 (finalMP p m n secBits' false) n [] s n hG le_rfl]
    have hG' : Good p m n (n * m) (seqA m f n s) (seqS m f n s) 0 := by
      have hl := length_seqF p m f hL hfl n s hs
      rw [seqF_eq, List.length_append] at hl
      have hsl : (seqS m f n s).length = p.seedLen := length_seqS p m f hL hfl n s hs
      refine ⟨hsl, Nat.zero_le _, ?_⟩
      omega
    simp only [List.nil_append]
    rw [run_finalMP p m n secBits' false _ _ (by have := hG'.acc; simpa using this) hG'.seed,
      PMF.pure_map]
    simp [PRFMAC.dec1_encodeTuple_single,seqF_eq]

/-- The cost constant of `G'` with the loop. -/
noncomputable def seqLoopCP : ℕ :=
  500000 * (prepMP p m n secBits').cost *
    MLoop.loopC (stepMP p m n secBits') (finalMP p m n secBits' false) (stBound p n (n * m)) n + (wordMP (encodeTuple [[]])).cost

/-- **The cost of `G'` with the loop**: `≤ seqLoopCP · PRG.cost(g)^6`. -/
theorem cost_seqLoopImplP_le :
    PRG.cost (seqLoopImplP p m n secBits' g) ≤ seqLoopCP p m n secBits' * PRG.cost g ^ 6 := by
  have ec : ∀ h : Impl PRG.sig, PRG.cost h = (h.machine PRG.Alg.gen).cost := fun _ => rfl
  rw [ec, ec]
  set G := g.machine PRG.Alg.gen
  have hX : 1 ≤ G.cost ^ 6 := Nat.one_le_pow _ _ G.one_le_cost
  simp only [seqLoopImplP]
  split_ifs
  · calc (wordMP (encodeTuple [[]])).cost ≤ (wordMP (encodeTuple [[]])).cost * G.cost ^ 6 := Nat.le_mul_of_pos_right _ hX
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold seqLoopCP; omega)
  · have h1 := Machine.cost_andThenLin_le_mul (prepMP p m n secBits')
      (MLoop.loopMachine G (stepMP p m n secBits') (finalMP p m n secBits' false) (stBound p n (n * m)) n)
    have h2 := MLoop.cost_loopMachine_le_pow G (stepMP p m n secBits') (finalMP p m n secBits' false)
      (stBound p n (n * m)) n
    calc (genLMP p m n secBits' G).cost ≤ 500000 * (prepMP p m n secBits').cost *
          (MLoop.loopMachine G (stepMP p m n secBits') (finalMP p m n secBits' false) (stBound p n (n * m)) n).cost :=
          h1
      _ ≤ 500000 * (prepMP p m n secBits').cost *
          (MLoop.loopC (stepMP p m n secBits') (finalMP p m n secBits' false) (stBound p n (n * m)) n * G.cost ^ 6) := by
          gcongr
      _ = 500000 * (prepMP p m n secBits').cost *
          MLoop.loopC (stepMP p m n secBits') (finalMP p m n secBits' false) (stBound p n (n * m)) n * G.cost ^ 6 := by
          ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold seqLoopCP; omega)

end GenLoop

section AdvLoop

variable (p : PRG.Params) (m n secBits' t : ℕ)

/-- **The preparation of `B` with the loop** (`L ≥ 1`). -/
noncomputable def preBLP (G : Machine) : Machine :=
  (sampMP p m n secBits' t).andThenLin (MLoop.loopMachine G (stepMP p m n secBits') (finalMP p m n secBits' true)
    (stBound p n (n * m)) n)

/-- **The adversary `B` with the loop.** -/
noncomputable def machBLP (G A : Machine) : Machine :=
  if p.outLen = 0 then ((wordMP (PRG.challengeWord (seqParams p m n secBits') []))).andThenLin A
  else (preBLP p m n secBits' t G).andThenLin A

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The law of the preparation with the loop.** -/
theorem run_preBLP (hn : n ≤ 2^t) (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (z : List Bool) (hz : z.length = p.outLen) :
    (preBLP p m n secBits' t (g.machine PRG.Alg.gen)).run (PRG.challengeWord p z) =
      (NumberKit.expSampler (2 ^ t) t).bind fun j =>
        (uniformWord (n * m)).bind fun c => (uniformWord p.seedLen).bind fun s' =>
          PMF.pure (PRG.challengeWord (seqParams p m n secBits') (embS m n f j z c s')) := by
  set R := (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepMP p m n secBits') (finalMP p m n secBits' true)
    (stBound p n (n * m)) n).run with hR
  have hx : (PRG.challengeWord p z).length ≤ inB p := by
    rw [PRG.challengeWord, PRFMAC.length_two, hz, inB]
  have hdx : (decL (PRG.challengeWord p z)).getD 1 [] = z := by
    simp [PRG.challengeWord, decL_encodeTuple]
  rw [preBLP, Machine.run_andThenLin, run_sampMP p m n secBits' t hn z hz, PMF.bind_map]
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
      rw [hR, run_loopP p m n secBits' g f hf hL hfl hL0 _ n acc s k hG hG.rounds,
        run_finalMP p m n secBits' true _ _ (by have := hG'.acc; simpa using this) hG'.seed,
        seqF_eq,List.append_assoc]
      rfl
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
theorem reductionLaw_machBLP (hn : n ≤ 2^t) (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (A : Machine) :
    ReductionLaw p m n secBits' t f A (machBLP p m n secBits' t (g.machine PRG.Alg.gen) A) := by
  intro z hz
  unfold machBLP
  split_ifs with h0
  · rw [Machine.run_andThenLin, run_wordMP, PMF.pure_bind]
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
    rw [Machine.run_andThenLin, run_preBLP p m n secBits' t g f hn hf hL hfl hL0 z hz, redLaw]
    simp only [PMF.bind_bind, PMF.pure_bind]

/-- **The cost factor of the reduction with the loop**: depends only on `p, m, n, λ', t`. -/
noncomputable def redLoopFP : ℕ :=
  500000 * (500000 * (sampMP p m n secBits' t).cost *
    MLoop.loopC (stepMP p m n secBits') (finalMP p m n secBits' true) (stBound p n (n * m)) n) +
    500000 * ((wordMP (PRG.challengeWord (seqParams p m n secBits') []))).cost

/-- **The cost of `B` with the loop**: `≤ redLoopFP · cost(G)^6 · cost A`. -/
theorem cost_machBLP_le (G A : Machine) :
    (machBLP p m n secBits' t G A).cost ≤ redLoopFP p m n secBits' t * G.cost ^ 6 * A.cost := by
  have hX : 1 ≤ G.cost ^ 6 := Nat.one_le_pow _ _ G.one_le_cost
  have hA := A.one_le_cost
  unfold machBLP
  split_ifs
  · have h1 := Machine.cost_andThenLin_le_mul ((wordMP (PRG.challengeWord (seqParams p m n secBits') []))) A
    calc _ ≤ 500000 * ((wordMP (PRG.challengeWord (seqParams p m n secBits') []))).cost * A.cost := h1
      _ ≤ 500000 * ((wordMP (PRG.challengeWord (seqParams p m n secBits') []))).cost * G.cost ^ 6 * A.cost :=
          Nat.mul_le_mul_right A.cost (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ _ := by gcongr; unfold redLoopFP; omega
  · have h1 := Machine.cost_andThenLin_le_mul (preBLP p m n secBits' t G) A
    have h2 := Machine.cost_andThenLin_le_mul (sampMP p m n secBits' t)
      (MLoop.loopMachine G (stepMP p m n secBits') (finalMP p m n secBits' true) (stBound p n (n * m)) n)
    have h3 := MLoop.cost_loopMachine_le_pow G (stepMP p m n secBits') (finalMP p m n secBits' true)
      (stBound p n (n * m)) n
    calc _ ≤ 500000 * (preBLP p m n secBits' t G).cost * A.cost := h1
      _ ≤ 500000 * (500000 * (sampMP p m n secBits' t).cost * (MLoop.loopC (stepMP p m n secBits')
            (finalMP p m n secBits' true) (stBound p n (n * m)) n * G.cost ^ 6)) * A.cost := by
          gcongr
          exact h2.trans (by gcongr)
      _ = 500000 * (500000 * (sampMP p m n secBits' t).cost * MLoop.loopC (stepMP p m n secBits')
            (finalMP p m n secBits' true) (stBound p n (n * m)) n) * G.cost ^ 6 * A.cost := by ring
      _ ≤ _ := by gcongr; unfold redLoopFP; omega

end AdvLoop
end Foundations.PRGSeqP
