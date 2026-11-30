import Definitions.Def_Foundations_Impl_PRGParallel_Machines
import Definitions.Def_Foundations_MachineLoop

/-!
# The parallel composition of a PRG (Theorem 3.2) with one re-entered copy of the PRG's machine

`Def_Foundations_Impl_PRGParallel_Machines` builds `G'` (the `n`-wise parallel composition) and
the adversary `B` of Theorem 3.2 with the unrolled chain `reps` of `n` calls of `g`'s machine, so
`PRG.cost G' ≤ parC · cost(g)^n` and `cost B ≤ redF · cost(g)^n · cost A`, and the security loss
in bits grows like `n · log₂ cost(g)`. Here the chain is the **loop machine**
`MLoop.loopMachine g stepM Fin N n` of `Def_Foundations_MachineLoop` (one copy of `g`'s machine
re-entered in every round), with the same glue machines.

* `run_loop_st`: the chain law (as `run_reps`), from `MLoop.run_loopMachine`.
* `parLoopImpl`: `G' = prepM ⨟ loop(n) ⨟ finGM`; `isParallel_parLoopImpl`;
  **`cost_parLoopImpl_le`**: `PRG.cost G' ≤ parLoopC · cost(g)^6`.
* `machBL`: `B = (sampB ⨟ loop(n) ⨟ finB) ⨟ A`; `reductionLaw_machBL`;
  **`cost_machBL_le`**: `cost B ≤ redLoopF · cost(g)^6 · cost A`.
* **`parallel_secure_loop`**: Theorem 3.2 with these machines: the loss is `2t + log₂ F +
  6 log₂ cost(g)` bits, independent of `n` in its dependence on `cost(g)`.

The constants depend only on `p, n, λ', t`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.PRGPar

open SigabaNeo Cslib Turing Foundations.Glue Foundations.Iterate

section LoopChain

variable (p : PRG.Params) (n auxB : ℕ) (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The chain with the loop machine**: from `stW aux xs []`, `|xs|` rounds then `Fin` is `Fin`
on `stW aux xs (xs.map f)`. -/
theorem run_loop_st (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (Fin : Machine) (aux : List Bool) (xs : List (List Bool)) (hG : Good p n auxB aux xs) :
    (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepM p n auxB) Fin (stBound p n auxB)
        xs.length).run (stW p aux xs []) = Fin.run (stW p aux xs (xs.map f)) := by
  set G := g.machine PRG.Alg.gen
  have hys : ∀ i, ∀ y ∈ (xs.take i).map f, y.length = p.outLen := by
    intro i y hy
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hfl x (hG.words x (List.mem_of_mem_take hx))
  have hlen : ∀ i, i ≤ xs.length → (stW p aux xs ((xs.take i).map f)).length ≤ stBound p n auxB :=
    fun i hi => length_stW_le p n auxB aux xs _ hG (by simp) (hys i)
  let Inv : ℕ → List Bool → Prop := fun j x =>
    ∃ i, i + j = xs.length ∧ x = stW p aux xs ((xs.take i).map f)
  have hround : ∀ j x, Inv (j + 1) x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧
      ((G.run u).bind fun w => (stepM p n auxB).run (MultiTapeTM.frame w ++ rest)) =
        (block p n auxB G).run x := by
    rintro j x ⟨i, hij, rfl⟩
    have hl := hlen i (by omega)
    rw [stW] at hl ⊢
    refine ⟨_, _, Tape.Prog.encodeTuple_cons _ _, ?_⟩
    rw [run_block p n auxB G _ _ hl]
    rfl
  have hinv : ∀ j x, Inv (j + 1) x → ∀ y ∈ ((block p n auxB G).run x).support, Inv j y := by
    rintro j x ⟨i, hij, rfl⟩ y hy
    rw [run_block_st p n auxB g f hf hfl hL aux xs hG i (by omega), PMF.support_pure,
      Set.mem_singleton_iff] at hy
    exact ⟨i + 1, by omega, hy⟩
  have hk : ∀ j i, i + j = xs.length →
      kpow (block p n auxB G).run j (stW p aux xs ((xs.take i).map f)) =
        PMF.pure (stW p aux xs (xs.map f)) := by
    intro j
    induction j with
    | zero => intro i hi; rw [kpow, show i = xs.length by omega, List.take_length]
    | succ j ih =>
      intro i hi
      show ((block p n auxB G).run _).bind _ = _
      rw [run_block_st p n auxB g f hf hfl hL aux xs hG i (by omega), PMF.pure_bind]
      exact ih (i + 1) (by omega)
  have h0 : stW p aux xs [] = stW p aux xs ((xs.take 0).map f) := by simp
  rw [h0, MLoop.run_loopMachine (block p n auxB G).run Inv hround hinv (stBound p n auxB)
    xs.length _ ⟨0, by omega, rfl⟩ (hlen 0 (by omega)), hk xs.length 0 (by omega), PMF.pure_bind]

end LoopChain

section GenLoop

variable (p : PRG.Params) (n secBits' : ℕ)

/-- **`G'` with the loop** (`L ≥ 1`). -/
noncomputable def genLM (G : Machine) : Machine :=
  (prepM p n secBits').andThenLin
    (MLoop.loopMachine G (stepM p n 0) (finGM p n) (stBound p n 0) n)

/-- **The parallel composition of `g` with the loop.** -/
noncomputable def parLoopImpl (g : Impl PRG.sig) : Impl PRG.sig where
  machine _ := if p.outLen = 0 then gen0M else genLM p n secBits' (g.machine PRG.Alg.gen)
  deterministic a _ := by
    have hdG := g.deterministic PRG.Alg.gen rfl
    split_ifs
    · exact deterministic_fixM _ _ _
    · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
        (MLoop.deterministic_loopMachine _ _ _ hdG (deterministic_fixM _ _ _)
          (deterministic_fixM _ _ _) _ _)

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The laws of the parallel composition with the loop.** -/
theorem isParallel_parLoopImpl (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) :
    IsParallel p n secBits' f (parLoopImpl p n secBits' g) := by
  intro s hs
  unfold PRG.gen
  rw [out1_eq_map _ _ rfl]
  simp only [parLoopImpl]
  by_cases h0 : p.outLen = 0
  · rw [if_pos h0, gen0M, run_fixM, PMF.pure_map]
    simp only [cut, Nat.le_zero, PRFMAC.dec1_encodeTuple_single, ite_self]
    congr 1
    symm
    refine flatten_eq_nil_of fun w hw => ?_
    simp only [List.mem_map] at hw
    obtain ⟨c, hc, rfl⟩ := hw
    have := hfl c (chunks_words _ n s hs c hc)
    rw [h0] at this
    exact List.length_eq_zero_iff.mp this
  · have hL : 0 < p.outLen := Nat.pos_of_ne_zero h0
    rw [if_neg h0, genLM, Machine.run_andThenLin, prepM, run_fixM_of_le _ _ (by
      rw [show (PRG.paramsWord (parParams p n secBits') :: [s]) =
        [PRG.paramsWord (parParams p n secBits'), s] from rfl, PRFMAC.length_two, hs, inBound])]
    simp only [prepF, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero, PMF.pure_bind]
    set xs := Lamport.chunks p.seedLen n s with hxs
    have hlen : xs.length = n := length_chunks _ n s
    have hw : ∀ x ∈ xs, x.length = p.seedLen := chunks_words _ n s hs
    have hG : Good p n 0 [] xs := ⟨by omega, hw, by simp⟩
    have hr := run_loop_st p n 0 g f hf hfl hL (finGM p n) [] xs hG
    rw [hlen] at hr
    have hys : ∀ y ∈ xs.map f, y.length = p.outLen := by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hfl x (hw x hx)
    rw [hr, finGM, run_fixM_of_le _ _ (length_stW_le p n 0 [] xs _ hG (by simp) hys),
      PMF.pure_map]
    simp [finGF, stW, PRFMAC.dec1_encodeTuple_single, parF, hxs]

/-- The cost constant of `G'` with the loop: depends only on `p, n, λ'`. -/
noncomputable def parLoopC : ℕ :=
  500000 * (prepM p n secBits').cost * MLoop.loopC (stepM p n 0) (finGM p n) (stBound p n 0) n +
    gen0M.cost

/-- **The cost of `G'` with the loop**: `≤ parLoopC · PRG.cost(g)^6`. -/
theorem cost_parLoopImpl_le :
    PRG.cost (parLoopImpl p n secBits' g) ≤ parLoopC p n secBits' * PRG.cost g ^ 6 := by
  have ec : ∀ h : Impl PRG.sig, PRG.cost h = (h.machine PRG.Alg.gen).cost := fun _ => rfl
  rw [ec, ec]
  set G := g.machine PRG.Alg.gen
  have hX : 1 ≤ G.cost ^ 6 := Nat.one_le_pow _ _ G.one_le_cost
  simp only [parLoopImpl]
  split_ifs
  · calc gen0M.cost ≤ gen0M.cost * G.cost ^ 6 := Nat.le_mul_of_pos_right _ hX
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold parLoopC; omega)
  · have h1 := Machine.cost_andThenLin_le_mul (prepM p n secBits')
      (MLoop.loopMachine G (stepM p n 0) (finGM p n) (stBound p n 0) n)
    have h2 := MLoop.cost_loopMachine_le_pow G (stepM p n 0) (finGM p n) (stBound p n 0) n
    calc (genLM p n secBits' G).cost ≤ 500000 * (prepM p n secBits').cost *
          (MLoop.loopMachine G (stepM p n 0) (finGM p n) (stBound p n 0) n).cost := h1
      _ ≤ 500000 * (prepM p n secBits').cost *
          (MLoop.loopC (stepM p n 0) (finGM p n) (stBound p n 0) n * G.cost ^ 6) := by gcongr
      _ = 500000 * (prepM p n secBits').cost *
          MLoop.loopC (stepM p n 0) (finGM p n) (stBound p n 0) n * G.cost ^ 6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold parLoopC; omega)

end GenLoop

section AdvLoop

variable (p : PRG.Params) (n secBits' t : ℕ)

/-- **The preparation of `B` with the loop** (`L ≥ 1`). -/
noncomputable def preBL (G : Machine) : Machine :=
  (sampB p n t).andThenLin (MLoop.loopMachine G (stepM p n (auxBd p n t)) (finB p n secBits' t)
    (stBound p n (auxBd p n t)) n)

/-- **The adversary `B` with the loop**: the preparation, then `A`. -/
noncomputable def machBL (G A : Machine) : Machine :=
  if p.outLen = 0 then (preB0 p n secBits').andThenLin A
  else (preBL p n secBits' t G).andThenLin A

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The law of the preparation with the loop** (`L ≥ 1`). -/
theorem run_preBL (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (r : List Bool) (hr : r.length = p.outLen) :
    (preBL p n secBits' t (g.machine PRG.Alg.gen)).run (PRG.challengeWord p r) =
      (NumberKit.expSampler (2 ^ t) t).bind fun j =>
        (Lamport.uniformWords p.seedLen n).bind fun xs =>
          (Lamport.uniformWords p.outLen n).bind fun us =>
            PMF.pure (PRG.challengeWord (parParams p n secBits') (embW n j r us (xs.map f)).flatten) := by
  set R := (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepM p n (auxBd p n t)) (finB p n secBits' t)
    (stBound p n (auxBd p n t)) n).run with hR
  have hx : (PRG.challengeWord p r).length ≤ inB p := by
    rw [PRG.challengeWord, PRFMAC.length_two, hr, inB]
  have hdx : (decL (PRG.challengeWord p r)).getD 1 [] = r := by
    simp [PRG.challengeWord, decL_encodeTuple]
  rw [preBL, Machine.run_andThenLin, sampB, run_randM _ _ hx, PMF.bind_map]
  -- split the coins
  have hs1 := BitString.uniformList_bind_split t (n * p.seedLen + n * p.outLen)
    (fun a w' => R (core2 p n t r a (w'.take (n * p.seedLen)) (w'.drop (n * p.seedLen))))
  have hs2 : ∀ a, ((BitString.uniformList (n * p.seedLen + n * p.outLen)).bind fun w' =>
      R (core2 p n t r a (w'.take (n * p.seedLen)) (w'.drop (n * p.seedLen)))) =
      (BitString.uniformList (n * p.seedLen)).bind fun b =>
        (BitString.uniformList (n * p.outLen)).bind fun c => R (core2 p n t r a b c) :=
    fun a => BitString.uniformList_bind_split _ _ (fun b c => R (core2 p n t r a b c))
  rw [show (R ∘ fun w => sampBF p n t (PRG.challengeWord p r) w) = fun w =>
      R (core2 p n t r (w.take t) ((w.drop t).take (n * p.seedLen))
        ((w.drop t).drop (n * p.seedLen))) from by
    funext w; rw [Function.comp_apply, sampBF, hdx]]
  refine hs1.trans ?_
  simp only [hs2]
  -- the chain on every sampled state
  have e2 : ∀ a ∈ (BitString.uniformList t).support,
      ((BitString.uniformList (n * p.seedLen)).bind fun b =>
        (BitString.uniformList (n * p.outLen)).bind fun c => R (core2 p n t r a b c)) =
      (fun j => (Lamport.uniformWords p.seedLen n).bind fun xs =>
          (Lamport.uniformWords p.outLen n).bind fun us =>
            PMF.pure (PRG.challengeWord (parParams p n secBits') (embW n j r us (xs.map f)).flatten))
        (SigabaNeo.Lattices.Algo.val a % 2 ^ t) := by
    intro a _
    have hj : SigabaNeo.Lattices.Algo.val a % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
    simp only
    rw [← Lamport.uniformList_chunks p.seedLen n, PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro b hb
    have hbl := BitString.length_of_mem_support_uniformList hb
    simp only [Function.comp_apply]
    rw [← Lamport.uniformList_chunks p.outLen n, PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro c hc
    have hcl := BitString.length_of_mem_support_uniformList hc
    simp only [Function.comp_apply]
    set xs := Lamport.chunks p.seedLen n b
    set us := Lamport.chunks p.outLen n c
    have hxl : xs.length = n := length_chunks _ n b
    have hxw : ∀ x ∈ xs, x.length = p.seedLen := chunks_words _ n b hbl
    have hul : us.length = n := length_chunks _ n c
    have huw : ∀ u ∈ us, u.length = p.outLen := chunks_words _ n c hcl
    have hG : Good p n (auxBd p n t) (auxW (SigabaNeo.Lattices.Algo.val a % 2 ^ t) r us) xs :=
      ⟨by omega, hxw, length_auxW p n t _ hj r hr us hul huw⟩
    have hrr := run_loop_st p n (auxBd p n t) g f hf hfl hL (finB p n secBits' t) _ xs hG
    rw [hxl] at hrr
    have hys : ∀ y ∈ xs.map f, y.length = p.outLen := by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact hfl x (hxw x hx)
    rw [hR, core2, hrr, finB, run_fixM_of_le _ _ (length_stW_le p n _ _ xs _ hG (by simp) hys),
      finBF_stW]
  rw [Probability.PMF.bind_congr_on_support _ _ _ e2]
  exact LamportR.bind_coins t (2 ^ t) (fun j => (Lamport.uniformWords p.seedLen n).bind fun xs =>
    (Lamport.uniformWords p.outLen n).bind fun us =>
      PMF.pure (PRG.challengeWord (parParams p n secBits') (embW n j r us (xs.map f)).flatten))

/-- **The reduction law of `B` with the loop.** -/
theorem reductionLaw_machBL (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (A : Machine) :
    ReductionLaw p n secBits' t f A (machBL p n secBits' t (g.machine PRG.Alg.gen) A) := by
  intro r hr
  unfold machBL
  split_ifs with h0
  · rw [Machine.run_andThenLin, preB0, run_fixM, PMF.pure_bind]
    simp only [cut, ite_self]
    unfold redLaw
    have hin : ∀ j, ∀ xs ∈ (Lamport.uniformWords p.seedLen n).support,
        ∀ us ∈ (Lamport.uniformWords p.outLen n).support,
        A.run (PRG.challengeWord (parParams p n secBits') (embW n j r us (xs.map f)).flatten) =
          A.run (PRG.challengeWord (parParams p n secBits') []) := by
      intro j xs hxs us hus
      have hx := (Lamport.mem_support_uniformWords hxs).2
      have hu := (Lamport.mem_support_uniformWords hus).2
      have hr0 : r = [] := List.length_eq_zero_iff.mp (by rw [hr, h0])
      have hu0 : ∀ u ∈ us, u = [] := fun u hu' => List.length_eq_zero_iff.mp (by rw [hu u hu', h0])
      have hy0 : ∀ y ∈ xs.map f, y = [] := by
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨x, hx', rfl⟩ := hy
        exact List.length_eq_zero_iff.mp (by rw [hfl x (hx x hx'), h0])
      congr 2
      refine flatten_eq_nil_of fun w hw => ?_
      simp only [embW, List.mem_map] at hw
      obtain ⟨i, -, rfl⟩ := hw
      split_ifs
      · exact getD_nil_of hu0 i
      · exact hr0
      · exact getD_nil_of hy0 i
    symm
    calc _ = (NumberKit.expSampler (2 ^ t) t).bind fun _ =>
          (Lamport.uniformWords p.seedLen n).bind fun _ =>
            (Lamport.uniformWords p.outLen n).bind fun _ =>
              A.run (PRG.challengeWord (parParams p n secBits') []) := by
          refine congrArg _ (funext fun j => ?_)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun xs hxs => ?_
          exact Probability.PMF.bind_congr_on_support _ _ _ fun us hus => hin j xs hxs us hus
      _ = _ := by simp only [PMF.bind_const]
  · have hL : 0 < p.outLen := Nat.pos_of_ne_zero h0
    rw [Machine.run_andThenLin, run_preBL p n secBits' t g f hf hfl hL r hr, redLaw]
    simp only [PMF.bind_bind, PMF.pure_bind]

/-- **The cost factor of the reduction with the loop**: depends only on `p, n, λ', t`. -/
noncomputable def redLoopF : ℕ :=
  500000 * (500000 * (sampB p n t).cost *
    MLoop.loopC (stepM p n (auxBd p n t)) (finB p n secBits' t) (stBound p n (auxBd p n t)) n) +
    500000 * (preB0 p n secBits').cost

/-- **The cost of `B` with the loop**: `≤ redLoopF · cost(G)^6 · cost A`. -/
theorem cost_machBL_le (G A : Machine) :
    (machBL p n secBits' t G A).cost ≤ redLoopF p n secBits' t * G.cost ^ 6 * A.cost := by
  have hX : 1 ≤ G.cost ^ 6 := Nat.one_le_pow _ _ G.one_le_cost
  have hA := A.one_le_cost
  unfold machBL
  split_ifs
  · have h1 := Machine.cost_andThenLin_le_mul (preB0 p n secBits') A
    calc _ ≤ 500000 * (preB0 p n secBits').cost * A.cost := h1
      _ ≤ 500000 * (preB0 p n secBits').cost * G.cost ^ 6 * A.cost :=
          Nat.mul_le_mul_right A.cost (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ _ := by gcongr; unfold redLoopF; omega
  · have h1 := Machine.cost_andThenLin_le_mul (preBL p n secBits' t G) A
    have h2 := Machine.cost_andThenLin_le_mul (sampB p n t)
      (MLoop.loopMachine G (stepM p n (auxBd p n t)) (finB p n secBits' t)
        (stBound p n (auxBd p n t)) n)
    have h3 := MLoop.cost_loopMachine_le_pow G (stepM p n (auxBd p n t)) (finB p n secBits' t)
      (stBound p n (auxBd p n t)) n
    calc _ ≤ 500000 * (preBL p n secBits' t G).cost * A.cost := h1
      _ ≤ 500000 * (500000 * (sampB p n t).cost * (MLoop.loopC (stepM p n (auxBd p n t))
            (finB p n secBits' t) (stBound p n (auxBd p n t)) n * G.cost ^ 6)) * A.cost := by
          gcongr
          exact h2.trans (by gcongr)
      _ = 500000 * (500000 * (sampB p n t).cost * MLoop.loopC (stepM p n (auxBd p n t))
            (finB p n secBits' t) (stBound p n (auxBd p n t)) n) * G.cost ^ 6 * A.cost := by ring
      _ ≤ _ := by gcongr; unfold redLoopF; omega

end AdvLoop

/-! ### Theorem 3.2 with the loop machines -/

/-- **The machines of `G'` with the loop**: cost `≤ C · cost(g)^6`. -/
theorem impl_exists_loop_of_machines (p : PRG.Params) (n secBits' : ℕ) :
    ∃ C : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ g' : Impl PRG.sig, IsParallel p n secBits' f g' ∧ PRG.cost g' ≤ C * PRG.cost g ^ 6 :=
  ⟨parLoopC p n secBits', fun g f hf hfl =>
    ⟨parLoopImpl p n secBits' g, isParallel_parLoopImpl p n secBits' g f hf hfl,
      cost_parLoopImpl_le p n secBits' g⟩⟩

/-- **The reduction of Theorem 3.2 with the loop**: `cost B ≤ F · cost(g)^6 · cost A`. -/
theorem reduction_exists_loop_of_machines (p : PRG.Params) (n secBits' t : ℕ) :
    ∃ F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine, ∃ B : Machine,
        ReductionLaw p n secBits' t f A B ∧ B.cost ≤ F * PRG.cost g ^ 6 * A.cost :=
  ⟨redLoopF p n secBits' t, fun g f hf hfl A =>
    ⟨machBL p n secBits' t (g.machine PRG.Alg.gen) A,
      reductionLaw_machBL p n secBits' t g f hf hfl A,
      cost_machBL_le p n secBits' t (g.machine PRG.Alg.gen) A⟩⟩

/-- **Theorem 3.2 with the loop machines**: the cost exponent of `g` is `6`, independent of `n`. -/
theorem parallel_secure_loop_of_machines (p : PRG.Params) (n t secBits' : ℕ) (hn : n ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), Computes p g f →
      PRG.WellFormed p g →
      ∃ g' : Impl PRG.sig,
        IsParallel p n secBits' f g' ∧
        PRG.cost g' ≤ C * PRG.cost g ^ 6 ∧
        PRG.WellFormed (parParams p n secBits') g' ∧
        (PRG.Secure p g →
          (2 : ℝ) ^ secBits' * (2 ^ (2 * t) * ((F * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
          PRG.Secure (parParams p n secBits') g') := by
  refine ⟨parLoopC p n secBits', redLoopF p n secBits' t, fun g f hf hw => ?_⟩
  have hfl := length_of_wellFormed hf hw
  have hP := isParallel_parLoopImpl p n secBits' g f hf hfl
  refine ⟨parLoopImpl p n secBits' g, hP, cost_parLoopImpl_le p n secBits' g,
    wellFormed_par p n secBits' f hfl _ hP, fun hsec hpar => ?_⟩
  refine secure_of_reductionLaw p n secBits' t (redLoopF p n secBits' t * PRG.cost g ^ 6) hn g f
    hf hfl hsec _ hP (fun A => ⟨machBL p n secBits' t (g.machine PRG.Alg.gen) A,
      reductionLaw_machBL p n secBits' t g f hf hfl A,
      cost_machBL_le p n secBits' t (g.machine PRG.Alg.gen) A⟩) hpar

end Foundations.PRGPar
