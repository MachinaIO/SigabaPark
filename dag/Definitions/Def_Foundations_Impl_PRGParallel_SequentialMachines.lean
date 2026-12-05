import Definitions.Def_Foundations_Impl_PRGParallel_Sequential
import Definitions.Def_Foundations_Impl_PRGParallel_Machines

/-!
# The Blum–Micali composition of a PRG and the adversary of Theorem 3.3 as explicit machines

Boneh–Shoup (v0.6), Section 3.4.2. For **any** implementation `g` of `Foundations.PRG` computing a
function `f` from `{0,1}^ℓ` to `{0,1}^{m + ℓ}` (`PRGPar.Computes`), this file builds

* the machine of the `n`-wise sequential composition `G'` (`seqImpl`), with the laws
  `PRGSeq.IsSequential` (`isSequential_seqImpl`) and `PRG.cost ≤ seqC · PRG.cost(g)^n`;
* for every adversary `A` of `G'`, the adversary `B` of the proof of Theorem 3.3 (`machB`), with
  the reduction law `PRGSeq.ReductionLaw` and `cost B ≤ redF · PRG.cost(g)^n · cost A`;

and concludes **Theorem 3.3** with machines (`sequential_secure_of_machines`).

## The rounds (for `L = m + ℓ ≥ 1`)

A *state* is `sqW acc s k = ⟨⟨pw, s⟩, ⟨acc, 1^k, s⟩⟩`: the output so far `acc`, the current seed
`s` and the number `k` of rounds still to be applied. A *round* (`block`) runs `G`'s machine on
`⟨pw, s⟩` (`Carry.onFirst`) and a fixed step machine: if `k ≥ 1` it appends the first `m` bits of
`G(s)` to `acc` and continues with the last `ℓ` bits as seed and `k − 1`; if `k = 0` it ignores
`G(s)` (a dummy call). `n` rounds from `sqW acc s k` (`k ≤ n`) reach
`sqW (acc ‖ seqA k s) (seqS k s) 0` (`run_reps`), with `seqA k s ‖ seqS k s = seqF k s`.

* `G' = prep ⨟ reps finG n`: `prep` gives `sqW [] s n`, `finG` outputs `⟨acc ‖ s⟩`.
* `B = (sampB ⨟ reps finB n) ⨟ A`: on the challenge `z = (r, s)` and `t + nm + ℓ` fair coins
  (`j = val(first t) mod 2^t`, `c`, `s'`), `sampB` gives `sqW (c[0 .. jm) ‖ r) s (n − j − 1)` for
  `j < n` and `sqW c s' 0` otherwise; `finB` outputs the challenge word of `G'` on `acc ‖ s`.
  Every round calls `G` (a dummy call when `k = 0`), so the number of calls is always `n`.
* For `L = 0` (so `m = ℓ = 0`): constant machines.

## Cost

As for the parallel composition: `n` chained calls of `G`'s machine (`Machine.andThenLin`)
cost `≤ (500000 · blockK)^n · cost(G)^n · cost Fin`, a polynomial of degree `n` in `cost(G)`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.PRGSeq

open SigabaNeo Cslib Turing Foundations.Glue Foundations.PRGPar

/-! ### Split rounds -/

/-- The output blocks of `k` rounds. -/
def seqA (m : ℕ) (f : List Bool → List Bool) : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, s => (f s).take m ++ seqA m f k ((f s).drop m)

/-- The seed after `k` rounds. -/
def seqS (m : ℕ) (f : List Bool → List Bool) : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => seqS m f k ((f s).drop m)

theorem seqF_eq (m : ℕ) (f : List Bool → List Bool) :
    ∀ (k : ℕ) (s : List Bool), seqF m f k s = seqA m f k s ++ seqS m f k s
  | 0, s => rfl
  | k + 1, s => by
    simp only [seqF, seqA, seqS, seqF_eq m f k, List.append_assoc]

theorem length_seqS (p : PRG.Params) (m : ℕ) (f : List Bool → List Bool)
    (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) :
    ∀ (k : ℕ) (s : List Bool), s.length = p.seedLen → (seqS m f k s).length = p.seedLen
  | 0, _, hs => hs
  | k + 1, s, hs => length_seqS p m f hL hfl k ((f s).drop m) (by simp [hfl s hs, hL])

/-! ### The rounds -/

section Chain

variable (p : PRG.Params) (m n accB : ℕ)

/-- **A state**: `⟨⟨pw, s⟩, ⟨acc, 1^k, s⟩⟩`. -/
def sqW (acc s : List Bool) (k : ℕ) : List Bool :=
  encodeTuple [encodeTuple [PRG.paramsWord p, s], encodeTuple [acc, List.replicate k true, s]]

/-- The bound on the carried data. -/
def restBound : ℕ := 2 * accB + 2 * n + 2 * p.seedLen + 3

/-- The bound on the states. -/
def stBound : ℕ :=
  2 * (2 * (PRG.paramsWord p).length + 2 * p.seedLen + 2) + 2 * restBound p n accB + 2

/-- The bound on the inputs of the step. -/
def stepBound : ℕ := 2 * (2 * p.outLen + 1) + 2 * restBound p n accB + 2

/-- The step: from `⟨w, ⟨acc, 1^k, s⟩⟩`, with `y = dec1 w`: `sqW acc s 0` if `k = 0`, otherwise
`sqW (acc ‖ y[0 .. m)) y[m ..] (k − 1)`. -/
noncomputable def stepF (y : List Bool) : List Bool :=
  if ((decL ((decL y).getD 1 [])).getD 1 []).length = 0 then
    sqW p ((decL ((decL y).getD 1 [])).getD 0 []) ((decL ((decL y).getD 1 [])).getD 2 []) 0
  else
    sqW p (((decL ((decL y).getD 1 [])).getD 0 []) ++
        (StreamCipher.dec1 ((decL y).getD 0 [])).take m)
      ((StreamCipher.dec1 ((decL y).getD 0 [])).drop m)
      (((decL ((decL y).getD 1 [])).getD 1 []).length - 1)

/-- The fixed machine of the step. -/
noncomputable def stepM : Machine := fixM (stepBound p n accB) (stepF p m) []

/-- **A round**: one call of `G` on the first word of a state, then the step. -/
noncomputable def block (G : Machine) : Machine :=
  (Carry.onFirst G (stBound p n accB)).andThenLin (stepM p m n accB)

/-- **`j` rounds, then `Fin`.** -/
noncomputable def reps (G Fin : Machine) : ℕ → Machine
  | 0 => Fin
  | j + 1 => (block p m n accB G).andThenLin (reps G Fin j)

/-- A state is *good*: the seed has `ℓ` bits, `k ≤ n`, and `acc` leaves room for `k` blocks. -/
structure Good (acc s : List Bool) (k : ℕ) : Prop where
  seed : s.length = p.seedLen
  rounds : k ≤ n
  acc : acc.length + k * m ≤ accB

theorem length_rest_le (acc s : List Bool) (k : ℕ) (hG : Good p m n accB acc s k) :
    (encodeTuple [acc, List.replicate k true, s]).length ≤ restBound p n accB := by
  have := hG.seed
  have := hG.rounds
  have := hG.acc
  rw [PRFMAC.length_three, List.length_replicate, restBound]
  have : acc.length ≤ accB := le_trans (Nat.le_add_right _ _) hG.acc
  omega

theorem length_sqW_le (acc s : List Bool) (k : ℕ) (hG : Good p m n accB acc s k) :
    (sqW p acc s k).length ≤ stBound p n accB := by
  have hr := length_rest_le p m n accB acc s k hG
  rw [sqW, PRFMAC.length_two, PRFMAC.length_two, stBound, hG.seed]
  omega

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **One round.** -/
theorem run_block_sq (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (acc s : List Bool) (k : ℕ) (hG : Good p m n accB acc s k) :
    (block p m n accB (g.machine PRG.Alg.gen)).run (sqW p acc s k) =
      PMF.pure (if k = 0 then sqW p acc s 0
        else sqW p (acc ++ (f s).take m) ((f s).drop m) (k - 1)) := by
  have hlen := length_sqW_le p m n accB acc s k hG
  have hrest := length_rest_le p m n accB acc s k hG
  rw [sqW] at hlen ⊢
  rw [block, Machine.run_andThenLin, encodeTuple_two,
    Carry.run_onFirst _ _ _ _ (by rwa [← encodeTuple_two]), PMF.bind_map]
  rw [show PMF.pure (if k = 0 then sqW p acc s 0
        else sqW p (acc ++ (f s).take m) ((f s).drop m) (k - 1)) =
      ((g.machine PRG.Alg.gen).run (encodeTuple [PRG.paramsWord p, s])).bind
        (fun _ => PMF.pure (if k = 0 then sqW p acc s 0
          else sqW p (acc ++ (f s).take m) ((f s).drop m) (k - 1))) from (PMF.bind_const _ _).symm]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hw' := PRGPar.out_g p g f hf hfl hL0 s hG.seed w hw
  simp only [Function.comp_apply]
  rw [← encodeTuple_two, stepM, run_fixM_of_le _ _ ?_]
  · congr 1
    simp only [stepF, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ,
      List.length_replicate]
    rw [hw', ← Tape.Prog.encodeTuple_single, PRFMAC.dec1_encodeTuple_single]
  · rw [PRFMAC.length_two, hw', Tape.Prog.length_frame, hfl _ hG.seed, stepBound]
    omega

/-- **The rounds**: `r ≥ k` rounds from `sqW acc s k`, then `Fin`. -/
theorem run_reps (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (Fin : Machine) :
    ∀ (r : ℕ) (acc s : List Bool) (k : ℕ), Good p m n accB acc s k → k ≤ r →
      (reps p m n accB (g.machine PRG.Alg.gen) Fin r).run (sqW p acc s k) =
        Fin.run (sqW p (acc ++ seqA m f k s) (seqS m f k s) 0)
  | 0, acc, s, k, _, hk => by
    obtain rfl : k = 0 := by omega
    simp [reps, seqA, seqS]
  | r + 1, acc, s, k, hG, hk => by
    rw [reps, Machine.run_andThenLin, run_block_sq p m n accB g f hf hL hfl hL0 acc s k hG,
      PMF.pure_bind]
    rcases k with _ | k
    · simp only [if_true]
      exact run_reps hf hL hfl hL0 Fin r acc s 0 hG (Nat.zero_le _)
    · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      have hfs := hfl s hG.seed
      have hG' : Good p m n accB (acc ++ (f s).take m) ((f s).drop m) k := by
        refine ⟨by simp [hfs, hL], by have := hG.rounds; omega, ?_⟩
        have := hG.acc
        simp only [List.length_append, List.length_take, hfs, hL]
        rw [Nat.min_eq_left (by omega)]
        nlinarith
      rw [run_reps hf hL hfl hL0 Fin r _ _ k hG' (by omega)]
      simp [seqA, seqS, List.append_assoc]

theorem deterministic_reps (G Fin : Machine) (hG : G.Deterministic) (hF : Fin.Deterministic) :
    ∀ j, (reps p m n accB G Fin j).Deterministic
  | 0 => hF
  | j + 1 => Carry.deterministic_andThenLin _ _
      (Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst G hG _)
        (deterministic_fixM _ _ _))
      (deterministic_reps G Fin hG hF j)

/-- The cost factor of a round, per unit of cost of `G`. -/
noncomputable def blockK : ℕ :=
  500000 * Carry.onFirstFactor (stBound p n accB) * (stepM p m n accB).cost

theorem cost_block_le (G : Machine) : (block p m n accB G).cost ≤ blockK p m n accB * G.cost := by
  have h1 := Machine.cost_andThenLin_le_mul (Carry.onFirst G (stBound p n accB))
    (stepM p m n accB)
  have h2 := Carry.cost_onFirst_le G (stBound p n accB)
  calc (block p m n accB G).cost
      ≤ 500000 * (Carry.onFirst G (stBound p n accB)).cost * (stepM p m n accB).cost := h1
    _ ≤ 500000 * (Carry.onFirstFactor (stBound p n accB) * G.cost) * (stepM p m n accB).cost := by
        gcongr
    _ = blockK p m n accB * G.cost := by unfold blockK; ring

theorem cost_reps_le (G Fin : Machine) :
    ∀ j, (reps p m n accB G Fin j).cost ≤ (500000 * blockK p m n accB) ^ j * G.cost ^ j * Fin.cost
  | 0 => by simp [reps]
  | j + 1 => by
    have h1 := Machine.cost_andThenLin_le_mul (block p m n accB G) (reps p m n accB G Fin j)
    have h2 := cost_block_le p m n accB G
    have h3 := cost_reps_le G Fin j
    calc (reps p m n accB G Fin (j + 1)).cost
        ≤ 500000 * (block p m n accB G).cost * (reps p m n accB G Fin j).cost := h1
      _ ≤ 500000 * (blockK p m n accB * G.cost) *
          ((500000 * blockK p m n accB) ^ j * G.cost ^ j * Fin.cost) := by gcongr
      _ = (500000 * blockK p m n accB) ^ (j + 1) * G.cost ^ (j + 1) * Fin.cost := by ring

end Chain

/-! ### The machine of `G'` -/

section Gen

variable (p : PRG.Params) (m n secBits' : ℕ)

/-- The bound on the inputs of `G'`. -/
def inBound : ℕ := 2 * (PRG.paramsWord (seqParams p m n secBits')).length + 2 * p.seedLen + 2

/-- The preparation: `sqW [] s n`. -/
noncomputable def prepF (x : List Bool) : List Bool := sqW p [] ((decL x).getD 1 []) n

/-- The fixed machine of the preparation. -/
noncomputable def prepM : Machine := fixM (inBound p m n secBits') (prepF p n) []

/-- The output of `G'` from the final state: `⟨acc ‖ s⟩`. -/
noncomputable def finGF (y : List Bool) : List Bool :=
  encodeTuple [(decL ((decL y).getD 1 [])).getD 0 [] ++ (decL ((decL y).getD 1 [])).getD 2 []]

/-- The fixed machine of the output of `G'`. -/
noncomputable def finGM : Machine := fixM (stBound p n (n * m)) finGF []

/-- **The machine of `G'`** (`L ≥ 1`): the preparation, `n` rounds, the output. -/
noncomputable def genM (G : Machine) : Machine :=
  (prepM p m n secBits').andThenLin (reps p m n (n * m) G (finGM p m n) n)

/-- **The sequential composition of `g` as an implementation.** -/
noncomputable def seqImpl (g : Impl PRG.sig) : Impl PRG.sig where
  machine _ := if p.outLen = 0 then PRGPar.gen0M else genM p m n secBits' (g.machine PRG.Alg.gen)
  deterministic a _ := by
    have hdG := g.deterministic PRG.Alg.gen rfl
    split_ifs
    · exact deterministic_fixM _ _ _
    · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
        (deterministic_reps p m n _ _ _ hdG (deterministic_fixM _ _ _) _)

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The laws of the sequential composition.** -/
theorem isSequential_seqImpl (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) :
    IsSequential p m n secBits' f (seqImpl p m n secBits' g) := by
  intro s hs
  unfold PRG.gen
  rw [out1_eq_map _ _ rfl]
  simp only [seqImpl]
  by_cases h0 : p.outLen = 0
  · rw [if_pos h0, PRGPar.gen0M, run_fixM, PMF.pure_map]
    simp only [cut, Nat.le_zero, PRFMAC.dec1_encodeTuple_single, ite_self]
    congr 1
    have hl := length_seqF p m f hL hfl n s hs
    have hm : m = 0 := by omega
    have hs0 : p.seedLen = 0 := by omega
    exact (List.length_eq_zero_iff.mp (by rw [hl]; simp [hm, hs0])).symm
  · have hL0 : 0 < p.outLen := Nat.pos_of_ne_zero h0
    rw [if_neg h0, genM, Machine.run_andThenLin, prepM, run_fixM_of_le _ _ (by
      rw [show (PRG.paramsWord (seqParams p m n secBits') :: [s]) =
        [PRG.paramsWord (seqParams p m n secBits'), s] from rfl, PRFMAC.length_two, hs, inBound])]
    simp only [prepF, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero, PMF.pure_bind]
    have hG : Good p m n (n * m) [] s n := ⟨hs, le_rfl, by simp⟩
    rw [run_reps p m n (n * m) g f hf hL hfl hL0 (finGM p m n) n [] s n hG le_rfl]
    have hG' : Good p m n (n * m) (seqA m f n s) (seqS m f n s) 0 := by
      have hl := length_seqF p m f hL hfl n s hs
      rw [seqF_eq, List.length_append] at hl
      have hsl : (seqS m f n s).length = p.seedLen := length_seqS p m f hL hfl n s hs
      refine ⟨hsl, Nat.zero_le _, ?_⟩
      omega
    rw [finGM, run_fixM_of_le _ _ (by simpa using length_sqW_le p m n (n * m) _ _ 0 hG'),
      PMF.pure_map]
    simp [finGF, sqW, PRFMAC.dec1_encodeTuple_single, seqF_eq]

/-- The cost factor of `G'`. -/
noncomputable def seqC : ℕ :=
  500000 * (prepM p m n secBits').cost * ((500000 * blockK p m n (n * m)) ^ n *
    (finGM p m n).cost) + PRGPar.gen0M.cost

/-- **The cost of `G'`**: `≤ seqC · PRG.cost(g)^n`. -/
theorem cost_seqImpl_le :
    PRG.cost (seqImpl p m n secBits' g) ≤ seqC p m n secBits' * PRG.cost g ^ n := by
  have ec : ∀ h : Impl PRG.sig, PRG.cost h = (h.machine PRG.Alg.gen).cost := fun _ => rfl
  rw [ec, ec]
  set G := g.machine PRG.Alg.gen
  have hX : 1 ≤ G.cost ^ n := Nat.one_le_pow _ _ G.one_le_cost
  simp only [seqImpl]
  split_ifs
  · calc PRGPar.gen0M.cost ≤ PRGPar.gen0M.cost * G.cost ^ n := Nat.le_mul_of_pos_right _ hX
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold seqC; omega)
  · have h1 := Machine.cost_andThenLin_le_mul (prepM p m n secBits')
      (reps p m n (n * m) G (finGM p m n) n)
    have h2 := cost_reps_le p m n (n * m) G (finGM p m n) n
    calc (genM p m n secBits' G).cost ≤ 500000 * (prepM p m n secBits').cost *
          (reps p m n (n * m) G (finGM p m n) n).cost := h1
      _ ≤ 500000 * (prepM p m n secBits').cost *
          ((500000 * blockK p m n (n * m)) ^ n * G.cost ^ n * (finGM p m n).cost) := by gcongr
      _ = 500000 * (prepM p m n secBits').cost * ((500000 * blockK p m n (n * m)) ^ n *
          (finGM p m n).cost) * G.cost ^ n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold seqC; omega)

end Gen

/-! ### The adversary `B` -/

section Adv

variable (p : PRG.Params) (m n secBits' t : ℕ)

/-- The bound on `B`'s input. -/
def inB : ℕ := 2 * (PRG.paramsWord p).length + 2 * p.outLen + 2

/-- `B`'s initial state for the index `j`, the challenge `z`, the coins `c` and the seed `s'`. -/
def initS (j : ℕ) (z c s' : List Bool) : List Bool :=
  if j < n then sqW p (c.take (j * m) ++ z.take m) (z.drop m) (n - j - 1) else sqW p c s' 0

/-- The sampling, on the input `x` and the coins `w = a ++ c ++ s'`. -/
noncomputable def sampBF (x w : List Bool) : List Bool :=
  initS p m n (SigabaNeo.Lattices.Algo.val (w.take t) % 2 ^ t) ((decL x).getD 1 [])
    ((w.drop t).take (n * m)) ((w.drop t).drop (n * m))

/-- The fixed randomized machine of the sampling. -/
noncomputable def sampB : Machine :=
  randM (inB p) (t + (n * m + p.seedLen)) (sampBF p m n t) []

/-- From the final state to `A`'s input: the challenge word of `G'` on `acc ‖ s`. -/
noncomputable def finBF (y : List Bool) : List Bool :=
  PRG.challengeWord (seqParams p m n secBits')
    ((decL ((decL y).getD 1 [])).getD 0 [] ++ (decL ((decL y).getD 1 [])).getD 2 [])

/-- The fixed machine of the end of the preparation. -/
noncomputable def finB : Machine := fixM (stBound p n (n * m)) (finBF p m n secBits') []

/-- **The preparation of `B`** (`L ≥ 1`): the sampling, `n` rounds, `A`'s input. -/
noncomputable def preB (G : Machine) : Machine :=
  (sampB p m n t).andThenLin (reps p m n (n * m) G (finB p m n secBits') n)

/-- The preparation for `L = 0`. -/
noncomputable def preB0 : Machine :=
  fixM 0 (fun _ => PRG.challengeWord (seqParams p m n secBits') [])
    (PRG.challengeWord (seqParams p m n secBits') [])

/-- **The adversary `B`**: the preparation, then `A`. -/
noncomputable def machB (G A : Machine) : Machine :=
  if p.outLen = 0 then (preB0 p m n secBits').andThenLin A
  else (preB p m n secBits' t G).andThenLin A

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

theorem good_final (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (accB : ℕ)
    (acc s : List Bool) (k : ℕ) (hG : Good p m n accB acc s k) :
    Good p m n accB (acc ++ seqA m f k s) (seqS m f k s) 0 := by
  have hl := length_seqF p m f hL hfl k s hG.seed
  have hsl := length_seqS p m f hL hfl k s hG.seed
  rw [seqF_eq, List.length_append, hsl] at hl
  refine ⟨hsl, Nat.zero_le _, ?_⟩
  have := hG.acc
  simp only [List.length_append, Nat.zero_mul, Nat.add_zero]
  omega

theorem finBF_sqW (acc s : List Bool) :
    finBF p m n secBits' (sqW p acc s 0) =
      PRG.challengeWord (seqParams p m n secBits') (acc ++ s) := by
  simp [finBF, sqW, decL_encodeTuple]

/-- **The law of the preparation** (`L ≥ 1`) on the challenge `z ∈ {0,1}^L`. -/
theorem run_preB (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (z : List Bool) (hz : z.length = p.outLen) :
    (preB p m n secBits' t (g.machine PRG.Alg.gen)).run (PRG.challengeWord p z) =
      (NumberKit.expSampler (2 ^ t) t).bind fun j =>
        (uniformWord (n * m)).bind fun c => (uniformWord p.seedLen).bind fun s' =>
          PMF.pure (PRG.challengeWord (seqParams p m n secBits') (embS m n f j z c s')) := by
  set R := (reps p m n (n * m) (g.machine PRG.Alg.gen) (finB p m n secBits') n).run with hR
  have hx : (PRG.challengeWord p z).length ≤ inB p := by
    rw [PRG.challengeWord, PRFMAC.length_two, hz, inB]
  have hdx : (decL (PRG.challengeWord p z)).getD 1 [] = z := by
    simp [PRG.challengeWord, decL_encodeTuple]
  rw [preB, Machine.run_andThenLin, sampB, run_randM _ _ hx, PMF.bind_map]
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
      rw [hR, run_reps p m n (n * m) g f hf hL hfl hL0 _ n acc s k hG hG.rounds, finB,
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

/-- **The reduction law of `B`.** -/
theorem reductionLaw_machB (hf : Computes p g f) (hL : p.outLen = m + p.seedLen)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (A : Machine) :
    ReductionLaw p m n secBits' t f A (machB p m n secBits' t (g.machine PRG.Alg.gen) A) := by
  intro z hz
  unfold machB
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
    rw [Machine.run_andThenLin, run_preB p m n secBits' t g f hf hL hfl hL0 z hz, redLaw]
    simp only [PMF.bind_bind, PMF.pure_bind]

/-- **The cost factor of the reduction**: depends only on `p, m, n, λ', t`. -/
noncomputable def redF : ℕ :=
  500000 * (500000 * (sampB p m n t).cost *
    ((500000 * blockK p m n (n * m)) ^ n * (finB p m n secBits').cost)) +
    500000 * (preB0 p m n secBits').cost

/-- **The cost of `B`**: `≤ redF · cost(G)^n · cost A`. -/
theorem cost_machB_le (G A : Machine) :
    (machB p m n secBits' t G A).cost ≤ redF p m n secBits' t * G.cost ^ n * A.cost := by
  have hX : 1 ≤ G.cost ^ n := Nat.one_le_pow _ _ G.one_le_cost
  unfold machB
  split_ifs
  · have h1 := Machine.cost_andThenLin_le_mul (preB0 p m n secBits') A
    calc _ ≤ 500000 * (preB0 p m n secBits').cost * A.cost := h1
      _ ≤ 500000 * (preB0 p m n secBits').cost * G.cost ^ n * A.cost :=
          Nat.mul_le_mul_right A.cost (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ _ := by gcongr; unfold redF; omega
  · have h1 := Machine.cost_andThenLin_le_mul (preB p m n secBits' t G) A
    have h2 := Machine.cost_andThenLin_le_mul (sampB p m n t)
      (reps p m n (n * m) G (finB p m n secBits') n)
    have h3 := cost_reps_le p m n (n * m) G (finB p m n secBits') n
    calc _ ≤ 500000 * (preB p m n secBits' t G).cost * A.cost := h1
      _ ≤ 500000 * (500000 * (sampB p m n t).cost * ((500000 * blockK p m n (n * m)) ^ n *
            G.cost ^ n * (finB p m n secBits').cost)) * A.cost := by
          gcongr
          exact h2.trans (by gcongr)
      _ = 500000 * (500000 * (sampB p m n t).cost * ((500000 * blockK p m n (n * m)) ^ n *
            (finB p m n secBits').cost)) * G.cost ^ n * A.cost := by ring
      _ ≤ _ := by gcongr; unfold redF; omega

end Adv

/-! ### Theorem 3.3 with machines -/

/-- **Theorem 3.3 (Boneh–Shoup), with machines**: for `L = m + ℓ` and `n ≤ 2^t` there are
constants `C, F` such that every well-formed `g` computing `f` has a sequential composition `g'`
(the laws `IsSequential`) of cost `≤ C · cost(g)^n`, well formed, and secure with `λ'` bits
whenever `g` is secure and `2^{λ'} · 2^{2t} · F · cost(g)^n ≤ 2^λ`. -/
theorem sequential_secure_of_machines (p : PRG.Params) (m n t secBits' : ℕ)
    (hL : p.outLen = m + p.seedLen) (hn : n ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), Computes p g f →
      PRG.WellFormed p g →
      ∃ g' : Impl PRG.sig,
        IsSequential p m n secBits' f g' ∧
        PRG.cost g' ≤ C * PRG.cost g ^ n ∧
        PRG.WellFormed (seqParams p m n secBits') g' ∧
        (PRG.Secure p g →
          (2 : ℝ) ^ secBits' * (2 ^ (2 * t) * ((F * PRG.cost g ^ n : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
          PRG.Secure (seqParams p m n secBits') g') := by
  refine ⟨seqC p m n secBits', redF p m n secBits' t, fun g f hf hw => ?_⟩
  have hfl := length_of_wellFormed hf hw
  have hP := isSequential_seqImpl p m n secBits' g f hf hL hfl
  refine ⟨seqImpl p m n secBits' g, hP, cost_seqImpl_le p m n secBits' g,
    wellFormed_seq p m n secBits' f hL hfl _ hP, fun hsec hpar => ?_⟩
  exact secure_of_reductionLaw p m n secBits' t (redF p m n secBits' t * PRG.cost g ^ n) hn hL g f
    hf hfl hsec _ hP (fun A => ⟨machB p m n secBits' t (g.machine PRG.Alg.gen) A,
      reductionLaw_machB p m n secBits' t g f hf hL hfl A,
      cost_machB_le p m n secBits' t (g.machine PRG.Alg.gen) A⟩) hpar

end Foundations.PRGSeq
