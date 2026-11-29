import Definitions.Def_Foundations_Impl_PRGParallel
import Definitions.Def_Foundations_Lamport_Reduction

/-!
# The parallel composition of a PRG and the adversary of Theorem 3.2 as explicit machines

Boneh–Shoup (v0.6), Section 3.4.1. For **any** implementation `g` of `Foundations.PRG` computing a
function `f` with `|f(s)| = L` on `{0,1}^ℓ` (`PRGPar.Computes`), this file builds

* the machine of the `n`-wise parallel composition `G'` (`parImpl`), with the laws
  `PRGPar.IsParallel` (`isParallel_parImpl`) and `PRG.cost ≤ parC · PRG.cost(g)^n`
  (`cost_parImpl_le`);
* for every adversary `A` of `G'`, the adversary `B` of `G` of the proof of Theorem 3.2
  (`machB`), with the reduction law `PRGPar.ReductionLaw` (`reductionLaw_machB`) and
  `cost B ≤ redF · PRG.cost(g)^n · cost A` (`cost_machB_le`);

and concludes **Theorem 3.2** with machines (`parallel_secure_of_machines`).

## The chain of calls (for `L ≥ 1`)

A *state* is `stW aux xs ys = ⟨⟨pw, x_{|ys|}⟩, ⟨aux, ⟨xs⟩, ⟨ys⟩⟩⟩` (the next call of `G` first,
the data carried along second; `pw` the parameter word of `G`). A *block* runs `G`'s machine on the
first word (`Carry.onFirst`) and appends `dec1 w = f(x_{|ys|})` to `ys` (a fixed step machine,
`Glue.fixM`); `reps G Fin n` is `n` blocks, then `Fin`. From `ys = []` the chain reaches
`ys = xs.map f` (`run_reps`). This is the chain of `Def_Foundations_Lamport_Machines`, over the
parameter word of a PRG.

* `G' = prep ⨟ reps finG n`: `prep` cuts the seed `s ∈ {0,1}^{nℓ}` into `xs` (`Lamport.chunks`),
  `finG` outputs `⟨(xs.map f).flatten⟩`.
* `B = (sampB ⨟ reps finB n) ⨟ A`: `sampB` reads the challenge `r` and draws `t + nℓ + nL` fair
  coins: the index `j = val(first t coins) mod 2^t` (exactly uniform on `{0, …, 2^t − 1}`), the
  seeds `xs` and the blocks `us`; `finB` outputs `A`'s input, the challenge word of `G'` on
  `(embW n j r us (xs.map f)).flatten`.
* For `L = 0`: `G'` and `B`'s preparation are constant machines.

## Cost

`Machine.andThenLin` multiplies costs (`cost ≤ 500000 · cost M₁ · cost M₂`), so the chain of `n`
calls costs `≤ (500000 · blockK)^n · cost(G)^n · cost Fin`: **polynomial of degree `n` in the cost
of `G`**, not linear. A linear bound needs a loop re-entering a single copy of `G`'s machine (see
`Def_Foundations_Iterate`), not built here. For a fixed repetition parameter `n` this is an explicit
polynomial; the security loss in bits is `2t + log₂ redF + n · log₂ cost(G)`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.PRGPar

open SigabaNeo Cslib Turing Foundations.Glue

/-! ### The chain -/

section Chain

variable (p : PRG.Params) (n auxB : ℕ)

/-- **A state**: the next call `⟨pw, x_{|ys|}⟩` first, then `⟨aux, ⟨xs⟩, ⟨ys⟩⟩`. -/
def stW (aux : List Bool) (xs ys : List (List Bool)) : List Bool :=
  encodeTuple [encodeTuple [PRG.paramsWord p, xs.getD ys.length []],
    encodeTuple [aux, encodeTuple xs, encodeTuple ys]]

/-- The bound on the carried data `⟨aux, ⟨xs⟩, ⟨ys⟩⟩`. -/
def restBound : ℕ :=
  2 * auxB + 2 * (n * (2 * p.seedLen + 1)) + 2 * (n * (2 * p.outLen + 1)) + 3

/-- The bound on the states. -/
def stBound : ℕ :=
  2 * (2 * (PRG.paramsWord p).length + 2 * p.seedLen + 2) + 2 * restBound p n auxB + 2

/-- The bound on the inputs of the step. -/
def stepBound : ℕ := 2 * (2 * p.outLen + 1) + 2 * restBound p n auxB + 2

/-- The step: from `⟨w, ⟨aux, ⟨xs⟩, ⟨ys⟩⟩⟩` to `stW aux xs (ys ++ [dec1 w])`. -/
noncomputable def stepF (y : List Bool) : List Bool :=
  stW p ((decL ((decL y).getD 1 [])).getD 0 []) (decL ((decL ((decL y).getD 1 [])).getD 1 []))
    (decL ((decL ((decL y).getD 1 [])).getD 2 []) ++ [StreamCipher.dec1 ((decL y).getD 0 [])])

/-- The fixed machine of the step. -/
noncomputable def stepM : Machine := fixM (stepBound p n auxB) (stepF p) []

/-- **A block**: one call of `G` on the first word of a state, then the step. -/
noncomputable def block (G : Machine) : Machine :=
  (Carry.onFirst G (stBound p n auxB)).andThenLin (stepM p n auxB)

/-- **`j` blocks, then `Fin`.** -/
noncomputable def reps (G Fin : Machine) : ℕ → Machine
  | 0 => Fin
  | j + 1 => (block p n auxB G).andThenLin (reps G Fin j)

/-- A state is *good*: `xs` holds at most `n` seeds of `ℓ` bits, `aux` is short. -/
structure Good (aux : List Bool) (xs : List (List Bool)) : Prop where
  len : xs.length ≤ n
  words : ∀ x ∈ xs, x.length = p.seedLen
  aux : aux.length ≤ auxB

theorem length_rest_le (aux : List Bool) (xs ys : List (List Bool)) (hG : Good p n auxB aux xs)
    (hys : ys.length ≤ xs.length) (hy : ∀ y ∈ ys, y.length = p.outLen) :
    (encodeTuple [aux, encodeTuple xs, encodeTuple ys]).length ≤ restBound p n auxB := by
  have h1 := length_encodeTuple_eq xs p.seedLen hG.words
  have h2 := length_encodeTuple_eq ys p.outLen hy
  have h3 := hG.aux
  have h4 := hG.len
  rw [PRFMAC.length_three, h1, h2, restBound]
  have : ys.length * (2 * p.outLen + 1) ≤ n * (2 * p.outLen + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have : xs.length * (2 * p.seedLen + 1) ≤ n * (2 * p.seedLen + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem length_stW_le (aux : List Bool) (xs ys : List (List Bool)) (hG : Good p n auxB aux xs)
    (hys : ys.length ≤ xs.length) (hy : ∀ y ∈ ys, y.length = p.outLen) :
    (stW p aux xs ys).length ≤ stBound p n auxB := by
  have hr := length_rest_le p n auxB aux xs ys hG hys hy
  have hx : (xs.getD ys.length []).length ≤ p.seedLen := by
    by_cases h : ys.length < xs.length
    · rw [List.getD_eq_getElem _ _ h]; exact (hG.words _ (List.getElem_mem h)).le
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  rw [stW, PRFMAC.length_two, PRFMAC.length_two, stBound]
  omega

/-- The run of a block on a state word `⟨u, r⟩`. -/
theorem run_block (G : Machine) (u r : List Bool)
    (hlen : (encodeTuple [u, r]).length ≤ stBound p n auxB) :
    (block p n auxB G).run (encodeTuple [u, r]) =
      (G.run u).bind (fun w => (stepM p n auxB).run (encodeTuple [w, r])) := by
  rw [block, Machine.run_andThenLin, encodeTuple_two u r,
    Carry.run_onFirst _ _ _ _ (by rwa [← encodeTuple_two]), PMF.bind_map]
  rfl

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- The output words of `g` on `x ∈ {0,1}^ℓ`, for `L ≥ 1`: `frame (f x)`. -/
theorem out_g (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (x : List Bool) (hx : x.length = p.seedLen) (w : List Bool)
    (hw : w ∈ ((g.machine PRG.Alg.gen).run (encodeTuple [PRG.paramsWord p, x])).support) :
    w = MultiTapeTM.frame (f x) := by
  have he : PRG.gen p g x =
      ((g.machine PRG.Alg.gen).run (encodeTuple [PRG.paramsWord p, x])).map StreamCipher.dec1 :=
    out1_eq_map g PRG.Alg.gen rfl _ _
  have hd : StreamCipher.dec1 w = f x := by
    have hm : StreamCipher.dec1 w ∈ (PRG.gen p g x).support := by
      rw [he]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    rw [hf x hx, PMF.support_pure] at hm
    exact hm
  rw [← hd]
  refine StreamCipher.frame_dec1 w ?_
  rw [hd]; intro h; have := hfl x hx; rw [h] at this; simp at this; omega

/-- **One block**: from `ys = (xs.take i).map f` to `(xs.take (i + 1)).map f`. -/
theorem run_block_st (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (aux : List Bool) (xs : List (List Bool)) (hG : Good p n auxB aux xs) (i : ℕ)
    (hi : i < xs.length) :
    (block p n auxB (g.machine PRG.Alg.gen)).run (stW p aux xs ((xs.take i).map f)) =
      PMF.pure (stW p aux xs ((xs.take (i + 1)).map f)) := by
  have hli : ((xs.take i).map f).length = i := by simp; omega
  have hxi : xs.getD i [] = xs[i] := List.getD_eq_getElem _ _ hi
  have hwx : xs[i].length = p.seedLen := hG.words _ (List.getElem_mem hi)
  have hys : ∀ y ∈ (xs.take i).map f, y.length = p.outLen := by
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hfl x (hG.words x (List.mem_of_mem_take hx))
  have hlen := length_stW_le p n auxB aux xs _ hG (by rw [hli]; omega) hys
  rw [stW] at hlen ⊢
  rw [run_block p n auxB _ _ _ hlen, hli, hxi]
  rw [show PMF.pure (stW p aux xs ((xs.take (i + 1)).map f)) =
      ((g.machine PRG.Alg.gen).run (encodeTuple [PRG.paramsWord p, xs[i]])).bind
        (fun _ => PMF.pure (stW p aux xs ((xs.take (i + 1)).map f))) from
      (PMF.bind_const _ _).symm]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hw' := out_g p g f hf hfl hL xs[i] hwx w hw
  have hrest := length_rest_le p n auxB aux xs ((xs.take i).map f) hG (by rw [hli]; omega) hys
  rw [stepM, run_fixM_of_le _ _ ?_]
  · congr 1
    simp only [stepF, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ, stW]
    rw [hw', ← Tape.Prog.encodeTuple_single, PRFMAC.dec1_encodeTuple_single]
    rw [List.take_succ_eq_append_getElem hi, List.map_append]
    rfl
  · rw [PRFMAC.length_two, hw', Tape.Prog.length_frame, hfl _ hwx, stepBound]
    omega

/-- **The chain**: `j` blocks from `ys = (xs.take i).map f` with `i + j = |xs|`, then `Fin` on the
state with `ys = xs.map f`. -/
theorem run_reps (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (Fin : Machine) (aux : List Bool) (xs : List (List Bool)) (hG : Good p n auxB aux xs) :
    ∀ j i, i + j = xs.length →
      (reps p n auxB (g.machine PRG.Alg.gen) Fin j).run (stW p aux xs ((xs.take i).map f)) =
        Fin.run (stW p aux xs (xs.map f))
  | 0, i, h => by
    rw [reps, show i = xs.length by omega, List.take_length]
  | j + 1, i, h => by
    rw [reps, Machine.run_andThenLin, run_block_st p n auxB g f hf hfl hL aux xs hG i (by omega),
      PMF.pure_bind]
    exact run_reps hf hfl hL Fin aux xs hG j (i + 1) (by omega)

theorem deterministic_reps (G Fin : Machine) (hG : G.Deterministic) (hF : Fin.Deterministic) :
    ∀ j, (reps p n auxB G Fin j).Deterministic
  | 0 => hF
  | j + 1 => Carry.deterministic_andThenLin _ _
      (Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst G hG _)
        (deterministic_fixM _ _ _))
      (deterministic_reps G Fin hG hF j)

/-- The cost factor of a block, per unit of cost of `G`. -/
noncomputable def blockK : ℕ :=
  500000 * Carry.onFirstFactor (stBound p n auxB) * (stepM p n auxB).cost

theorem cost_block_le (G : Machine) : (block p n auxB G).cost ≤ blockK p n auxB * G.cost := by
  have h1 := Machine.cost_andThenLin_le_mul (Carry.onFirst G (stBound p n auxB)) (stepM p n auxB)
  have h2 := Carry.cost_onFirst_le G (stBound p n auxB)
  calc (block p n auxB G).cost
      ≤ 500000 * (Carry.onFirst G (stBound p n auxB)).cost * (stepM p n auxB).cost := h1
    _ ≤ 500000 * (Carry.onFirstFactor (stBound p n auxB) * G.cost) * (stepM p n auxB).cost := by
        gcongr
    _ = blockK p n auxB * G.cost := by unfold blockK; ring

/-- **The cost of `j` blocks**: `(500000 · blockK · cost G)^j · cost Fin`. -/
theorem cost_reps_le (G Fin : Machine) :
    ∀ j, (reps p n auxB G Fin j).cost ≤ (500000 * blockK p n auxB) ^ j * G.cost ^ j * Fin.cost
  | 0 => by simp [reps]
  | j + 1 => by
    have h1 := Machine.cost_andThenLin_le_mul (block p n auxB G) (reps p n auxB G Fin j)
    have h2 := cost_block_le p n auxB G
    have h3 := cost_reps_le G Fin j
    calc (reps p n auxB G Fin (j + 1)).cost
        ≤ 500000 * (block p n auxB G).cost * (reps p n auxB G Fin j).cost := h1
      _ ≤ 500000 * (blockK p n auxB * G.cost) *
          ((500000 * blockK p n auxB) ^ j * G.cost ^ j * Fin.cost) := by gcongr
      _ = (500000 * blockK p n auxB) ^ (j + 1) * G.cost ^ (j + 1) * Fin.cost := by ring

end Chain

/-! ### The machine of `G'` -/

section Gen

variable (p : PRG.Params) (n secBits' : ℕ)

/-- The bound on the inputs of `G'`. -/
def inBound : ℕ :=
  2 * (PRG.paramsWord (parParams p n secBits')).length + 2 * (n * p.seedLen) + 2

/-- The preparation: the seed cut into `n` blocks, the initial state. -/
noncomputable def prepF (x : List Bool) : List Bool :=
  stW p [] (Lamport.chunks p.seedLen n ((decL x).getD 1 [])) []

/-- The fixed machine of the preparation. -/
noncomputable def prepM : Machine := fixM (inBound p n secBits') (prepF p n) []

/-- The output of `G'` from the final state: `⟨ys.flatten⟩`. -/
noncomputable def finGF (y : List Bool) : List Bool :=
  encodeTuple [(decL ((decL ((decL y).getD 1 [])).getD 2 [])).flatten]

/-- The fixed machine of the output of `G'`. -/
noncomputable def finGM : Machine := fixM (stBound p n 0) finGF []

/-- **The machine of `G'`** (`L ≥ 1`): the preparation, `n` calls of `G`, the output. -/
noncomputable def genM (G : Machine) : Machine :=
  (prepM p n secBits').andThenLin (reps p n 0 G (finGM p n) n)

/-- **The machine of `G'` for `L = 0`**: the constant output `⟨[]⟩`. -/
noncomputable def gen0M : Machine := fixM 0 (fun _ => encodeTuple [[]]) (encodeTuple [[]])

/-- **The parallel composition of `g` as an implementation.** -/
noncomputable def parImpl (g : Impl PRG.sig) : Impl PRG.sig where
  machine _ := if p.outLen = 0 then gen0M else genM p n secBits' (g.machine PRG.Alg.gen)
  deterministic a _ := by
    have hdG := g.deterministic PRG.Alg.gen rfl
    split_ifs
    · exact deterministic_fixM _ _ _
    · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
        (deterministic_reps p n 0 _ _ hdG (deterministic_fixM _ _ _) _)

theorem flatten_eq_nil_of {ws : List (List Bool)} (h : ∀ w ∈ ws, w = []) : ws.flatten = [] :=
  List.flatten_eq_nil_iff.mpr h

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The laws of the parallel composition.** -/
theorem isParallel_parImpl (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) :
    IsParallel p n secBits' f (parImpl p n secBits' g) := by
  intro s hs
  unfold PRG.gen
  rw [out1_eq_map _ _ rfl]
  simp only [parImpl]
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
    rw [if_neg h0, genM, Machine.run_andThenLin, prepM, run_fixM_of_le _ _ (by
      rw [show (PRG.paramsWord (parParams p n secBits') :: [s]) =
        [PRG.paramsWord (parParams p n secBits'), s] from rfl, PRFMAC.length_two, hs, inBound])]
    simp only [prepF, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero, PMF.pure_bind]
    set xs := Lamport.chunks p.seedLen n s with hxs
    have hlen : xs.length = n := length_chunks _ n s
    have hw : ∀ x ∈ xs, x.length = p.seedLen := chunks_words _ n s hs
    have hG : Good p n 0 [] xs := ⟨by omega, hw, by simp⟩
    have hr := run_reps p n 0 g f hf hfl hL (finGM p n) [] xs hG n 0 (by omega)
    simp only [List.take_zero, List.map_nil] at hr
    have hys : ∀ y ∈ xs.map f, y.length = p.outLen := by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hfl x (hw x hx)
    rw [hr, finGM, run_fixM_of_le _ _ (length_stW_le p n 0 [] xs _ hG (by simp) hys),
      PMF.pure_map]
    simp [finGF, stW, PRFMAC.dec1_encodeTuple_single, parF, hxs]

/-- The cost factor of `G'`: depends only on `p, n, λ'`. -/
noncomputable def parC : ℕ :=
  500000 * (prepM p n secBits').cost * ((500000 * blockK p n 0) ^ n * (finGM p n).cost) +
    gen0M.cost

/-- **The cost of `G'`**: `≤ parC · PRG.cost(g)^n`. -/
theorem cost_parImpl_le : PRG.cost (parImpl p n secBits' g) ≤ parC p n secBits' * PRG.cost g ^ n := by
  have ec : ∀ h : Impl PRG.sig, PRG.cost h = (h.machine PRG.Alg.gen).cost := fun _ => rfl
  rw [ec, ec]
  set G := g.machine PRG.Alg.gen
  have hX : 1 ≤ G.cost ^ n := Nat.one_le_pow _ _ G.one_le_cost
  simp only [parImpl]
  split_ifs
  · calc gen0M.cost ≤ gen0M.cost * G.cost ^ n := Nat.le_mul_of_pos_right _ hX
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold parC; omega)
  · have h1 := Machine.cost_andThenLin_le_mul (prepM p n secBits') (reps p n 0 G (finGM p n) n)
    have h2 := cost_reps_le p n 0 G (finGM p n) n
    calc (genM p n secBits' G).cost ≤ 500000 * (prepM p n secBits').cost *
          (reps p n 0 G (finGM p n) n).cost := h1
      _ ≤ 500000 * (prepM p n secBits').cost *
          ((500000 * blockK p n 0) ^ n * G.cost ^ n * (finGM p n).cost) := by gcongr
      _ = 500000 * (prepM p n secBits').cost * ((500000 * blockK p n 0) ^ n * (finGM p n).cost) *
          G.cost ^ n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold parC; omega)

end Gen

/-! ### The adversary `B` -/

section Adv

variable (p : PRG.Params) (n secBits' t : ℕ)

/-- The data carried along `B`'s chain: `⟨1^j, r, ⟨us⟩⟩`. -/
def auxW (j : ℕ) (r : List Bool) (us : List (List Bool)) : List Bool :=
  encodeTuple [List.replicate j true, r, encodeTuple us]

/-- The bound on `aux`. -/
def auxBd : ℕ := 2 * 2 ^ t + 2 * p.outLen + 2 * (n * (2 * p.outLen + 1)) + 3

/-- The bound on `B`'s input. -/
def inB : ℕ := 2 * (PRG.paramsWord p).length + 2 * p.outLen + 2

/-- The initial state from the challenge `r`, the index coins `a`, the seed coins `b` and the block
coins `c`. -/
def core2 (r a b c : List Bool) : List Bool :=
  stW p (auxW (SigabaNeo.Lattices.Algo.val a % 2 ^ t) r (Lamport.chunks p.outLen n c))
    (Lamport.chunks p.seedLen n b) []

/-- The sampling, on the input `x` and the coins `w = a ++ b ++ c`. -/
noncomputable def sampBF (x w : List Bool) : List Bool :=
  core2 p n t ((decL x).getD 1 []) (w.take t) ((w.drop t).take (n * p.seedLen))
    ((w.drop t).drop (n * p.seedLen))

/-- The fixed randomized machine of the sampling. -/
noncomputable def sampB : Machine :=
  randM (inB p) (t + (n * p.seedLen + n * p.outLen)) (sampBF p n t) []

/-- From the final state of the chain to `A`'s input. -/
noncomputable def finBF (y : List Bool) : List Bool :=
  PRG.challengeWord (parParams p n secBits')
    (embW n ((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 0 []).length
      ((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 1 [])
      (decL ((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 2 []))
      (decL ((decL ((decL y).getD 1 [])).getD 2 []))).flatten

/-- The fixed machine of the end of the preparation. -/
noncomputable def finB : Machine := fixM (stBound p n (auxBd p n t)) (finBF p n secBits') []

/-- **The preparation of `B`** (`L ≥ 1`): the sampling, `n` calls of `G`, `A`'s input. -/
noncomputable def preB (G : Machine) : Machine :=
  (sampB p n t).andThenLin (reps p n (auxBd p n t) G (finB p n secBits' t) n)

/-- The preparation for `L = 0`: `A`'s input is the challenge word of `G'` on the empty word. -/
noncomputable def preB0 : Machine :=
  fixM 0 (fun _ => PRG.challengeWord (parParams p n secBits') [])
    (PRG.challengeWord (parParams p n secBits') [])

/-- **The adversary `B`**: the preparation, then `A`. -/
noncomputable def machB (G A : Machine) : Machine :=
  if p.outLen = 0 then (preB0 p n secBits').andThenLin A
  else (preB p n secBits' t G).andThenLin A

theorem length_auxW (j : ℕ) (hj : j < 2 ^ t) (r : List Bool) (hr : r.length = p.outLen)
    (us : List (List Bool)) (hus : us.length = n) (hw : ∀ u ∈ us, u.length = p.outLen) :
    (auxW j r us).length ≤ auxBd p n t := by
  rw [auxW, PRFMAC.length_three, length_encodeTuple_eq us p.outLen hw, hus, hr, auxBd]
  simp only [List.length_replicate]
  omega

theorem finBF_stW (j : ℕ) (r : List Bool) (us xs ys : List (List Bool)) :
    finBF p n secBits' (stW p (auxW j r us) xs ys) =
      PRG.challengeWord (parParams p n secBits') (embW n j r us ys).flatten := by
  simp [finBF, stW, auxW, decL_encodeTuple]

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The law of the preparation** (`L ≥ 1`) on the challenge `r ∈ {0,1}^L`. -/
theorem run_preB (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (r : List Bool) (hr : r.length = p.outLen) :
    (preB p n secBits' t (g.machine PRG.Alg.gen)).run (PRG.challengeWord p r) =
      (NumberKit.expSampler (2 ^ t) t).bind fun j =>
        (Lamport.uniformWords p.seedLen n).bind fun xs =>
          (Lamport.uniformWords p.outLen n).bind fun us =>
            PMF.pure (PRG.challengeWord (parParams p n secBits') (embW n j r us (xs.map f)).flatten) := by
  set R := (reps p n (auxBd p n t) (g.machine PRG.Alg.gen) (finB p n secBits' t) n).run with hR
  have hx : (PRG.challengeWord p r).length ≤ inB p := by
    rw [PRG.challengeWord, PRFMAC.length_two, hr, inB]
  have hdx : (decL (PRG.challengeWord p r)).getD 1 [] = r := by
    simp [PRG.challengeWord, decL_encodeTuple]
  rw [preB, Machine.run_andThenLin, sampB, run_randM _ _ hx, PMF.bind_map]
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
    have hrr := run_reps p n (auxBd p n t) g f hf hfl hL (finB p n secBits' t) _ xs hG n 0
      (by omega)
    simp only [List.take_zero, List.map_nil] at hrr
    have hys : ∀ y ∈ xs.map f, y.length = p.outLen := by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact hfl x (hxw x hx)
    rw [hR, core2, hrr, finB, run_fixM_of_le _ _ (length_stW_le p n _ _ xs _ hG (by simp) hys),
      finBF_stW]
  rw [Probability.PMF.bind_congr_on_support _ _ _ e2]
  exact LamportR.bind_coins t (2 ^ t) (fun j => (Lamport.uniformWords p.seedLen n).bind fun xs =>
    (Lamport.uniformWords p.outLen n).bind fun us =>
      PMF.pure (PRG.challengeWord (parParams p n secBits') (embW n j r us (xs.map f)).flatten))

theorem getD_nil_of {l : List (List Bool)} (h : ∀ u ∈ l, u = []) (i : ℕ) : l.getD i [] = [] := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]

/-- **The reduction law of `B`.** -/
theorem reductionLaw_machB (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (A : Machine) :
    ReductionLaw p n secBits' t f A (machB p n secBits' t (g.machine PRG.Alg.gen) A) := by
  intro r hr
  unfold machB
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
    rw [Machine.run_andThenLin, run_preB p n secBits' t g f hf hfl hL r hr, redLaw]
    simp only [PMF.bind_bind, PMF.pure_bind]

/-- **The cost factor of the reduction**: depends only on `p, n, λ', t`. -/
noncomputable def redF : ℕ :=
  500000 * (500000 * (sampB p n t).cost *
    ((500000 * blockK p n (auxBd p n t)) ^ n * (finB p n secBits' t).cost)) +
    500000 * (preB0 p n secBits').cost

/-- **The cost of `B`**: `≤ redF · cost(G)^n · cost A`. -/
theorem cost_machB_le (G A : Machine) :
    (machB p n secBits' t G A).cost ≤ redF p n secBits' t * G.cost ^ n * A.cost := by
  have hX : 1 ≤ G.cost ^ n := Nat.one_le_pow _ _ G.one_le_cost
  have hA := A.one_le_cost
  unfold machB
  split_ifs
  · have h1 := Machine.cost_andThenLin_le_mul (preB0 p n secBits') A
    calc _ ≤ 500000 * (preB0 p n secBits').cost * A.cost := h1
      _ ≤ 500000 * (preB0 p n secBits').cost * G.cost ^ n * A.cost :=
          Nat.mul_le_mul_right A.cost (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ _ := by gcongr; unfold redF; omega
  · have h1 := Machine.cost_andThenLin_le_mul (preB p n secBits' t G) A
    have h2 := Machine.cost_andThenLin_le_mul (sampB p n t)
      (reps p n (auxBd p n t) G (finB p n secBits' t) n)
    have h3 := cost_reps_le p n (auxBd p n t) G (finB p n secBits' t) n
    calc _ ≤ 500000 * (preB p n secBits' t G).cost * A.cost := h1
      _ ≤ 500000 * (500000 * (sampB p n t).cost * ((500000 * blockK p n (auxBd p n t)) ^ n *
            G.cost ^ n * (finB p n secBits' t).cost)) * A.cost := by
          gcongr
          exact h2.trans (by gcongr)
      _ = 500000 * (500000 * (sampB p n t).cost * ((500000 * blockK p n (auxBd p n t)) ^ n *
            (finB p n secBits' t).cost)) * G.cost ^ n * A.cost := by ring
      _ ≤ _ := by gcongr; unfold redF; omega

end Adv

/-! ### Theorem 3.2 with machines -/

/-- **The machines of `G'`**: the statement of `Foundations.PRGPar.impl_exists`. -/
theorem impl_exists_of_machines (p : PRG.Params) (n secBits' : ℕ) :
    ∃ C : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ g' : Impl PRG.sig, IsParallel p n secBits' f g' ∧ PRG.cost g' ≤ C * PRG.cost g ^ n :=
  ⟨parC p n secBits', fun g f hf hfl =>
    ⟨parImpl p n secBits' g, isParallel_parImpl p n secBits' g f hf hfl,
      cost_parImpl_le p n secBits' g⟩⟩

/-- **The reduction of Theorem 3.2 as a machine**: the statement of
`Foundations.PRGPar.reduction_exists`. -/
theorem reduction_exists_of_machines (p : PRG.Params) (n secBits' t : ℕ) :
    ∃ F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine, ∃ B : Machine,
        ReductionLaw p n secBits' t f A B ∧ B.cost ≤ F * PRG.cost g ^ n * A.cost :=
  ⟨redF p n secBits' t, fun g f hf hfl A =>
    ⟨machB p n secBits' t (g.machine PRG.Alg.gen) A,
      reductionLaw_machB p n secBits' t g f hf hfl A,
      cost_machB_le p n secBits' t (g.machine PRG.Alg.gen) A⟩⟩

/-- **Theorem 3.2 (Boneh–Shoup), with machines**: for `n ≤ 2^t` there are constants `C, F` such
that every well-formed `g` computing `f` has a parallel composition `g'` (the laws `IsParallel`)
of cost `≤ C · cost(g)^n`, well formed, and secure with `λ'` bits whenever `g` is secure and
`2^{λ'} · 2^{2t} · F · cost(g)^n ≤ 2^λ`. -/
theorem parallel_secure_of_machines (p : PRG.Params) (n t secBits' : ℕ) (hn : n ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), Computes p g f →
      PRG.WellFormed p g →
      ∃ g' : Impl PRG.sig,
        IsParallel p n secBits' f g' ∧
        PRG.cost g' ≤ C * PRG.cost g ^ n ∧
        PRG.WellFormed (parParams p n secBits') g' ∧
        (PRG.Secure p g →
          (2 : ℝ) ^ secBits' * (2 ^ (2 * t) * ((F * PRG.cost g ^ n : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
          PRG.Secure (parParams p n secBits') g') := by
  refine ⟨parC p n secBits', redF p n secBits' t, fun g f hf hw => ?_⟩
  have hfl := length_of_wellFormed hf hw
  have hP := isParallel_parImpl p n secBits' g f hf hfl
  refine ⟨parImpl p n secBits' g, hP, cost_parImpl_le p n secBits' g,
    wellFormed_par p n secBits' f hfl _ hP, fun hsec hpar => ?_⟩
  refine secure_of_reductionLaw p n secBits' t (redF p n secBits' t * PRG.cost g ^ n) hn g f hf hfl
    hsec _ hP (fun A => ⟨machB p n secBits' t (g.machine PRG.Alg.gen) A,
      reductionLaw_machB p n secBits' t g f hf hfl A,
      cost_machB_le p n secBits' t (g.machine PRG.Alg.gen) A⟩) hpar

end Foundations.PRGPar
