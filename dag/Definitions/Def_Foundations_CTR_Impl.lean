import Definitions.Def_Foundations_Impl_CTR
import Definitions.Def_Foundations_ElGamal_Machines

/-!
# Randomized counter mode as an explicit implementation (Boneh–Shoup Theorem 5.3)

For **any** well-formed implementation `f` of `Foundations.PRF` over `({0,1}^κ, {0,1}^n, {0,1}^m)`
and a bound `ℓ` on the number of blocks, this file builds the machines of the counter-mode cipher
(`ctrImpl`) with the laws `CTR.IsCTRImpl` (`isCTRImpl_ctrImpl`) and
`Cipher.cost ≤ ctrK · PRF.cost(f)^ℓ` (`cost_ctrImpl_le`).

## The chain of calls (for `m ≥ 1`)

A *state* is `stW aux xs ys = ⟨xs[|ys|], ⟨aux, ⟨xs⟩, ⟨ys⟩⟩⟩`: the next call word first, the data
carried along second. A *block* runs `F`'s machine on the first word (`Carry.onFirst`) and appends
`dec1 w` to `ys` (a fixed step machine, `Glue.fixM`); `reps M Fin j` is `j` blocks, then `Fin`
(the chain of `Def_Foundations_Impl_PRGParallel_Machines`, over arbitrary call words). From
`ys = []` the chain reaches `ys = xs.map F` (`run_reps`), when `M` outputs `frame (F x)` on each
call word `x`.

* `E = sampM ⨟ reps M finEM ℓ`: `sampM` (a fixed randomized machine, `Glue.randM`) draws the IV
  `x ←R {0,1}^n` and writes the state with the `ℓ` call words `⟨pw_F, k, x + j⟩` (`j < ℓ`) and
  `aux = ⟨x, msg⟩`; `finEM` outputs `⟨⟨x, msg ⊕ y₀ ‖ … ‖ y_{ℓ−1}⟩⟩`. The `xor` reads only the first
  `|msg| = v · m` pad bits, i.e. `g(x) ‖ … ‖ g(x + v − 1)` (`xorWord_append_of_le`); the extra calls
  are deterministic and do not change the law.
* `D = prepDM ⨟ reps M finDM ℓ`, deterministic, the same on `⟨x, c⟩` without coins.
* For `m = 0` every message is empty and `E`, `D` are fixed machines (`E0`, `D0`).

## Cost

`Machine.andThenLin` multiplies costs, so the chain of `ℓ` calls costs
`≤ (500000 · blockK)^ℓ · cost(F)^ℓ · cost(Fin)`: **polynomial of degree `ℓ` in the cost of `F`**
(the constant `ctrK` depends only on the parameters). A bound linear in `cost F` needs a loop
re-entering a single copy of `F`'s machine.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.CTRI

open SigabaNeo Cslib Turing Foundations.Glue Foundations.CTR

/-! ### The chain over call words -/

section Chain

variable (ℓ XB L auxB : ℕ)

/-- **A state**: the next call word first, then `⟨aux, ⟨xs⟩, ⟨ys⟩⟩`. -/
def stW (aux : List Bool) (xs ys : List (List Bool)) : List Bool :=
  encodeTuple [xs.getD ys.length [], encodeTuple [aux, encodeTuple xs, encodeTuple ys]]

/-- The bound on the carried data. -/
def restBound : ℕ := 2 * auxB + 2 * (ℓ * (2 * XB + 1)) + 2 * (ℓ * (2 * L + 1)) + 3

/-- The bound on the states. -/
def stBound : ℕ := 2 * XB + 2 * restBound ℓ XB L auxB + 2

/-- The bound on the inputs of the step. -/
def stepBound : ℕ := 2 * (2 * L + 1) + 2 * restBound ℓ XB L auxB + 2

/-- The step: from `⟨w, ⟨aux, ⟨xs⟩, ⟨ys⟩⟩⟩` to `stW aux xs (ys ++ [dec1 w])`. -/
noncomputable def stepF (y : List Bool) : List Bool :=
  stW ((decL ((decL y).getD 1 [])).getD 0 []) (decL ((decL ((decL y).getD 1 [])).getD 1 []))
    (decL ((decL ((decL y).getD 1 [])).getD 2 []) ++ [StreamCipher.dec1 ((decL y).getD 0 [])])

/-- The fixed machine of the step. -/
noncomputable def stepM : Machine := fixM (stepBound ℓ XB L auxB) stepF []

/-- **A block**: one call of `M` on the first word of a state, then the step. -/
noncomputable def block (M : Machine) : Machine :=
  (Carry.onFirst M (stBound ℓ XB L auxB)).andThenLin (stepM ℓ XB L auxB)

/-- **`j` blocks, then `Fin`.** -/
noncomputable def reps (M Fin : Machine) : ℕ → Machine
  | 0 => Fin
  | j + 1 => (block ℓ XB L auxB M).andThenLin (reps M Fin j)

/-- A state is *good*: at most `ℓ` call words of at most `XB` bits, `aux` short. -/
def Good (aux : List Bool) (xs : List (List Bool)) : Prop :=
  xs.length ≤ ℓ ∧ (∀ x ∈ xs, x.length ≤ XB) ∧ aux.length ≤ auxB

theorem length_rest_le (aux : List Bool) (xs ys : List (List Bool)) (hG : Good ℓ XB auxB aux xs)
    (hys : ys.length ≤ xs.length) (hy : ∀ y ∈ ys, y.length = L) :
    (encodeTuple [aux, encodeTuple xs, encodeTuple ys]).length ≤ restBound ℓ XB L auxB := by
  obtain ⟨h4, hw, h3⟩ := hG
  have h1 := Glue.length_encodeTuple_le xs XB hw
  have h2 := Glue.length_encodeTuple_eq ys L hy
  rw [PRFMAC.length_three, h2, restBound]
  have : ys.length * (2 * L + 1) ≤ ℓ * (2 * L + 1) := Nat.mul_le_mul_right _ (by omega)
  have : xs.length * (2 * XB + 1) ≤ ℓ * (2 * XB + 1) := Nat.mul_le_mul_right _ h4
  omega

theorem length_stW_le (aux : List Bool) (xs ys : List (List Bool)) (hG : Good ℓ XB auxB aux xs)
    (hys : ys.length ≤ xs.length) (hy : ∀ y ∈ ys, y.length = L) :
    (stW aux xs ys).length ≤ stBound ℓ XB L auxB := by
  have hr := length_rest_le ℓ XB L auxB aux xs ys hG hys hy
  have hx : (xs.getD ys.length []).length ≤ XB := by
    by_cases h : ys.length < xs.length
    · rw [List.getD_eq_getElem _ _ h]; exact hG.2.1 _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  rw [stW, PRFMAC.length_two, stBound]
  omega

/-- The run of a block on a state word `⟨u, r⟩`. -/
theorem run_block (M : Machine) (u r : List Bool)
    (hlen : (encodeTuple [u, r]).length ≤ stBound ℓ XB L auxB) :
    (block ℓ XB L auxB M).run (encodeTuple [u, r]) =
      (M.run u).bind (fun w => (stepM ℓ XB L auxB).run (encodeTuple [w, r])) := by
  rw [block, Machine.run_andThenLin, Glue.encodeTuple_two u r,
    Carry.run_onFirst _ _ _ _ (by rwa [← Glue.encodeTuple_two]), PMF.bind_map]
  rfl

/-- **One block**: from `ys = (xs.take i).map F` to `(xs.take (i + 1)).map F`, when `M` outputs
`frame (F x)` on the call words. -/
theorem run_block_st (M : Machine) (F : List Bool → List Bool) (aux : List Bool)
    (xs : List (List Bool)) (hG : Good ℓ XB auxB aux xs)
    (hM : ∀ x ∈ xs, M.run x = PMF.pure (MultiTapeTM.frame (F x)) ∧ (F x).length = L)
    (i : ℕ) (hi : i < xs.length) :
    (block ℓ XB L auxB M).run (stW aux xs ((xs.take i).map F)) =
      PMF.pure (stW aux xs ((xs.take (i + 1)).map F)) := by
  have hli : ((xs.take i).map F).length = i := by simp; omega
  have hxi : xs.getD i [] = xs[i] := List.getD_eq_getElem _ _ hi
  have hys : ∀ y ∈ (xs.take i).map F, y.length = L := by
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hM x (List.mem_of_mem_take hx)).2
  have hlen := length_stW_le ℓ XB L auxB aux xs _ hG (by rw [hli]; omega) hys
  rw [stW] at hlen ⊢
  rw [run_block ℓ XB L auxB _ _ _ hlen, hli, hxi, (hM _ (List.getElem_mem hi)).1, PMF.pure_bind]
  have hrest := length_rest_le ℓ XB L auxB aux xs ((xs.take i).map F) hG (by rw [hli]; omega) hys
  rw [stepM, run_fixM_of_le _ _ ?_]
  · congr 1
    simp only [stepF, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ, stW]
    rw [← Tape.Prog.encodeTuple_single, PRFMAC.dec1_encodeTuple_single]
    rw [List.take_succ_eq_append_getElem hi, List.map_append]
    rfl
  · rw [PRFMAC.length_two, Tape.Prog.length_frame, (hM _ (List.getElem_mem hi)).2, stepBound]
    omega

/-- **The chain**: `j` blocks from `ys = (xs.take i).map F` with `i + j = |xs|`, then `Fin` on the
state with `ys = xs.map F`. -/
theorem run_reps (M : Machine) (F : List Bool → List Bool) (Fin : Machine) (aux : List Bool)
    (xs : List (List Bool)) (hG : Good ℓ XB auxB aux xs)
    (hM : ∀ x ∈ xs, M.run x = PMF.pure (MultiTapeTM.frame (F x)) ∧ (F x).length = L) :
    ∀ j i, i + j = xs.length →
      (reps ℓ XB L auxB M Fin j).run (stW aux xs ((xs.take i).map F)) =
        Fin.run (stW aux xs (xs.map F))
  | 0, i, h => by
    rw [reps, show i = xs.length by omega, List.take_length]
  | j + 1, i, h => by
    rw [reps, Machine.run_andThenLin, run_block_st ℓ XB L auxB M F aux xs hG hM i (by omega),
      PMF.pure_bind]
    exact run_reps M F Fin aux xs hG hM j (i + 1) (by omega)

theorem deterministic_reps (M Fin : Machine) (hM : M.Deterministic) (hF : Fin.Deterministic) :
    ∀ j, (reps ℓ XB L auxB M Fin j).Deterministic
  | 0 => hF
  | j + 1 => Carry.deterministic_andThenLin _ _
      (Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst M hM _)
        (deterministic_fixM _ _ _))
      (deterministic_reps M Fin hM hF j)

/-- The cost factor of a block, per unit of cost of `M`. -/
noncomputable def blockK : ℕ :=
  500000 * Carry.onFirstFactor (stBound ℓ XB L auxB) * (stepM ℓ XB L auxB).cost

theorem cost_block_le (M : Machine) : (block ℓ XB L auxB M).cost ≤ blockK ℓ XB L auxB * M.cost := by
  have h1 := Machine.cost_andThenLin_le_mul (Carry.onFirst M (stBound ℓ XB L auxB))
    (stepM ℓ XB L auxB)
  have h2 := Carry.cost_onFirst_le M (stBound ℓ XB L auxB)
  calc (block ℓ XB L auxB M).cost
      ≤ 500000 * (Carry.onFirst M (stBound ℓ XB L auxB)).cost * (stepM ℓ XB L auxB).cost := h1
    _ ≤ 500000 * (Carry.onFirstFactor (stBound ℓ XB L auxB) * M.cost) *
        (stepM ℓ XB L auxB).cost := by gcongr
    _ = blockK ℓ XB L auxB * M.cost := by unfold blockK; ring

/-- **The cost of `j` blocks**: `(500000 · blockK · cost M)^j · cost Fin`. -/
theorem cost_reps_le (M Fin : Machine) :
    ∀ j, (reps ℓ XB L auxB M Fin j).cost ≤
      (500000 * blockK ℓ XB L auxB) ^ j * M.cost ^ j * Fin.cost
  | 0 => by simp [reps]
  | j + 1 => by
    have h1 := Machine.cost_andThenLin_le_mul (block ℓ XB L auxB M) (reps ℓ XB L auxB M Fin j)
    have h2 := cost_block_le ℓ XB L auxB M
    have h3 := cost_reps_le M Fin j
    calc (reps ℓ XB L auxB M Fin (j + 1)).cost
        ≤ 500000 * (block ℓ XB L auxB M).cost * (reps ℓ XB L auxB M Fin j).cost := h1
      _ ≤ 500000 * (blockK ℓ XB L auxB * M.cost) *
          ((500000 * blockK ℓ XB L auxB) ^ j * M.cost ^ j * Fin.cost) := by gcongr
      _ = (500000 * blockK ℓ XB L auxB) ^ (j + 1) * M.cost ^ (j + 1) * Fin.cost := by ring

end Chain

/-! ### Words -/

theorem length_ctrW' (n : ℕ) (x : List Bool) (j : ℕ) : (ctrW n x j).length = n :=
  PRF.funWord_length _


theorem xorWord_append_of_le : ∀ (a b c : List Bool), a.length ≤ b.length →
    OTP.xorWord a (b ++ c) = OTP.xorWord a b
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, c, h => by
    simp only [List.cons_append, OTP.xorWord_cons, List.headD_cons, List.tail_cons]
    rw [xorWord_append_of_le xs ys c (by simpa using h)]

open Classical in
/-- The output of a deterministic machine, decoded. -/
noncomputable def outF (M : Machine) (c : List Bool) : List Bool :=
  if h : ∃ y, M.run c = PMF.pure y then StreamCipher.dec1 (Classical.choose h) else []

theorem run_outF (M : Machine) (hM : M.Deterministic) (c : List Bool) :
    ∃ w, M.run c = PMF.pure w ∧ outF M c = StreamCipher.dec1 w := by
  have h := ElGamalM.run_pure_of_det M hM c
  refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
  rw [outF, dif_pos h]

/-! ### The machines of counter mode -/

section Gen

variable (p : Cipher.Params) (pF : PRF.Params) (ℓ : ℕ)

/-- The longest message. -/
def msgMax : ℕ := p.msgLens.sup id

theorem le_msgMax {msg : List Bool} (h : Cipher.IsMsg p msg) : msg.length ≤ msgMax p :=
  Finset.le_sup (f := id) h

/-- The `ℓ` call words `⟨pw_F, k, x + j⟩` of `F`. -/
def calls (k x : List Bool) : List (List Bool) :=
  (List.range ℓ).map fun j => encodeTuple [PRF.paramsWord pF, k, ctrW pF.inLen x j]

/-- The bound on the call words. -/
def XBd : ℕ := 2 * (PRF.paramsWord pF).length + 2 * pF.keyLen + 2 * pF.inLen + 3

/-- The bound on the carried data `⟨x, msg⟩` (or the ciphertext `⟨x, c⟩`). -/
def auxBd : ℕ := 2 * pF.inLen + 2 * msgMax p + 2

/-- The bound on the inputs of `E` and `D`. -/
def inBd : ℕ := 2 * (Cipher.paramsWord p).length + 2 * pF.keyLen + 2 * auxBd p pF + 3

/-- The sampling of `E` on its input `⟨pw, k, msg⟩` and the coins `x`. -/
noncomputable def sampF (inp x : List Bool) : List Bool :=
  stW (encodeTuple [x, (decL inp).getD 2 []]) (calls pF ℓ ((decL inp).getD 1 []) x) []

/-- The fixed randomized machine of the sampling. -/
noncomputable def sampM : Machine := randM (inBd p pF) pF.inLen (sampF pF ℓ) []

/-- The output of `E` from the final state: `⟨⟨x, msg ⊕ ys.flatten⟩⟩`. -/
noncomputable def finEF (y : List Bool) : List Bool :=
  encodeTuple [encodeTuple [(decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 0 [],
    OTP.xorWord ((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 1 [])
      (decL ((decL ((decL y).getD 1 [])).getD 2 [])).flatten]]

/-- The fixed machine of the output of `E`. -/
noncomputable def finEM : Machine :=
  fixM (stBound ℓ (XBd pF) pF.outLen (auxBd p pF)) finEF []

/-- **The machine of `E`** (`m ≥ 1`): the sampling, `ℓ` calls of `F`, the output. -/
noncomputable def encM (M : Machine) : Machine :=
  (sampM p pF ℓ).andThenLin (reps ℓ (XBd pF) pF.outLen (auxBd p pF) M (finEM p pF ℓ) ℓ)

/-- The preparation of `D` on its input `⟨pw, k, ⟨x, c⟩⟩`. -/
noncomputable def prepDF (inp : List Bool) : List Bool :=
  stW ((decL inp).getD 2 []) (calls pF ℓ ((decL inp).getD 1 []) ((decL ((decL inp).getD 2 [])).getD 0 [])) []

/-- The fixed machine of the preparation of `D`. -/
noncomputable def prepDM : Machine := fixM (inBd p pF) (prepDF pF ℓ) []

/-- The output of `D` from the final state: `⟨c ⊕ ys.flatten⟩`. -/
noncomputable def finDF (y : List Bool) : List Bool :=
  encodeTuple [OTP.xorWord ((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 1 [])
    (decL ((decL ((decL y).getD 1 [])).getD 2 [])).flatten]

/-- The fixed machine of the output of `D`. -/
noncomputable def finDM : Machine :=
  fixM (stBound ℓ (XBd pF) pF.outLen (auxBd p pF)) finDF []

/-- **The machine of `D`** (`m ≥ 1`). -/
noncomputable def decM (M : Machine) : Machine :=
  (prepDM p pF ℓ).andThenLin (reps ℓ (XBd pF) pF.outLen (auxBd p pF) M (finDM p pF ℓ) ℓ)

/-- `E` for `m = 0`: `⟨⟨x, msg ⊕ []⟩⟩`. -/
noncomputable def E0 : Machine :=
  randM (inBd p pF) pF.inLen
    (fun inp x => encodeTuple [encodeTuple [x, OTP.xorWord ((decL inp).getD 2 []) []]]) []

/-- `D` for `m = 0`: `⟨c ⊕ []⟩`. -/
noncomputable def D0 : Machine :=
  fixM (inBd p pF) (fun inp => encodeTuple [OTP.xorWord ((decL ((decL inp).getD 2 [])).getD 1 []) []])
    []

/-- **Randomized counter mode over `f` as an implementation.** -/
noncomputable def ctrImpl (f : Impl PRF.sig) : Impl Cipher.sig where
  machine a := if a = Cipher.Alg.enc then
      (if pF.outLen = 0 then E0 p pF else encM p pF ℓ (f.machine PRF.Alg.eval))
    else (if pF.outLen = 0 then D0 p pF else decM p pF ℓ (f.machine PRF.Alg.eval))
  deterministic a ha := by
    have hdF := f.deterministic PRF.Alg.eval rfl
    by_cases h : a = Cipher.Alg.enc
    · subst h; simp [Cipher.sig] at ha
    · simp only [if_neg h]
      split_ifs
      · exact deterministic_fixM _ _ _
      · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
          (deterministic_reps _ _ _ _ _ _ hdF (deterministic_fixM _ _ _) _)

end Gen

/-! ### The laws -/

section Laws

variable (p : Cipher.Params) (pF : PRF.Params) (ℓ : ℕ) (f : Impl PRF.sig)

/-- `F(k, x)` is the decoded output of `F`'s machine on the call word. -/
theorem eval_eq_outF (k y : List Bool) :
    PRF.eval pF f k y =
      PMF.pure (outF (f.machine PRF.Alg.eval) (encodeTuple [PRF.paramsWord pF, k, y])) := by
  obtain ⟨w, hw, ho⟩ := run_outF (f.machine PRF.Alg.eval) (f.deterministic PRF.Alg.eval rfl)
    (encodeTuple [PRF.paramsWord pF, k, y])
  rw [PRF.eval, PRF.evalWith, out1_eq_map f PRF.Alg.eval rfl, show
    (PRF.paramsWord pF :: [k, y]) = [PRF.paramsWord pF, k, y] from rfl, hw, PMF.pure_map, ho]

/-- On the call words, `F`'s machine outputs the frame of `F(k, x + j)`, of `m ≥ 1` bits. -/
theorem hM_calls (hWF : PRF.WellFormed pF f) (hm : 0 < pF.outLen) (k : List Bool)
    (hk : k.length = pF.keyLen) (x : List Bool) :
    ∀ c ∈ calls pF ℓ k x, (f.machine PRF.Alg.eval).run c =
      PMF.pure (MultiTapeTM.frame (outF (f.machine PRF.Alg.eval) c)) ∧
        (outF (f.machine PRF.Alg.eval) c).length = pF.outLen := by
  intro c hc
  simp only [calls, List.mem_map, List.mem_range] at hc
  obtain ⟨j, -, rfl⟩ := hc
  obtain ⟨w, hw, ho⟩ := run_outF (f.machine PRF.Alg.eval) (f.deterministic PRF.Alg.eval rfl)
    (encodeTuple [PRF.paramsWord pF, k, ctrW pF.inLen x j])
  have hl : (outF (f.machine PRF.Alg.eval)
      (encodeTuple [PRF.paramsWord pF, k, ctrW pF.inLen x j])).length = pF.outLen := by
    refine hWF k (ctrW pF.inLen x j) hk (length_ctrW' _ _ _) _ ?_
    rw [eval_eq_outF]; exact (PMF.mem_support_pure_iff _ _).mpr rfl
  refine ⟨?_, hl⟩
  rw [hw, ho]
  congr 1
  refine StreamCipher.frame_dec1 w ?_
  rw [← ho]; intro h; rw [h] at hl; simp at hl; omega

/-- **The pad**: `padW` of `F(k, ·)` is the point mass at the decoded outputs. -/
theorem padW_eq (k x : List Bool) : ∀ (r i : ℕ),
    padW pF.inLen (PRF.eval pF f k) x i r = PMF.pure (((List.range' i r).map fun j =>
      outF (f.machine PRF.Alg.eval) (encodeTuple [PRF.paramsWord pF, k, ctrW pF.inLen x j])).flatten)
  | 0, i => by simp [padW]
  | r + 1, i => by
    rw [padW, eval_eq_outF, PMF.pure_bind, padW_eq k x r (i + 1), PMF.pure_map]
    simp [List.range'_succ]

/-- The `xor` reads only the first `v` blocks of the pad. -/
theorem xor_calls (k x msg : List Bool) (v : ℕ) (hv : v ≤ ℓ)
    (hl : msg.length = v * pF.outLen)
    (hlen : ∀ c ∈ calls pF ℓ k x, (outF (f.machine PRF.Alg.eval) c).length = pF.outLen) :
    OTP.xorWord msg (((calls pF ℓ k x).map (outF (f.machine PRF.Alg.eval))).flatten) =
      OTP.xorWord msg (((List.range' 0 v).map fun j =>
        outF (f.machine PRF.Alg.eval) (encodeTuple [PRF.paramsWord pF, k, ctrW pF.inLen x j])).flatten) := by
  have hsplit : List.range ℓ = List.range' 0 v ++ List.range' v (ℓ - v) := by
    have h := @List.range'_append_1 0 v (ℓ - v)
    rw [Nat.zero_add, show v + (ℓ - v) = ℓ by omega] at h
    rw [List.range_eq_range', h]
  rw [calls, List.map_map, hsplit, List.map_append, List.flatten_append]
  apply xorWord_append_of_le
  have : ∀ y ∈ (List.range' 0 v).map (fun j => outF (f.machine PRF.Alg.eval)
      (encodeTuple [PRF.paramsWord pF, k, ctrW pF.inLen x j])), y.length = pF.outLen := by
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    refine hlen _ ?_
    simp only [calls, List.mem_map, List.mem_range]
    exact ⟨j, by simp at hj; omega, rfl⟩
  rw [List.length_flatten, hl]
  have h2 : ((List.range' 0 v).map (fun j => outF (f.machine PRF.Alg.eval)
      (encodeTuple [PRF.paramsWord pF, k, ctrW pF.inLen x j]))).map List.length =
      List.replicate v pF.outLen := by
    rw [List.map_map]
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, fun b hb => ?_⟩
    simp only [List.mem_map, Function.comp_apply] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    exact this _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
  simp only [Function.comp_def] at h2 ⊢
  rw [h2, List.sum_replicate, smul_eq_mul]


theorem machine_enc :
    (ctrImpl p pF ℓ f).machine Cipher.Alg.enc =
      if pF.outLen = 0 then E0 p pF else encM p pF ℓ (f.machine PRF.Alg.eval) := by
  simp [ctrImpl]

theorem machine_dec :
    (ctrImpl p pF ℓ f).machine Cipher.Alg.dec =
      if pF.outLen = 0 then D0 p pF else decM p pF ℓ (f.machine PRF.Alg.eval) := by
  simp [ctrImpl, Cipher.Alg.enc, Cipher.Alg.dec]

theorem good_calls (k x aux : List Bool) (hk : k.length = pF.keyLen) (haux : aux.length ≤ auxBd p pF) :
    Good ℓ (XBd pF) (auxBd p pF) aux (calls pF ℓ k x) := by
  refine ⟨by simp [calls], fun c hc => ?_, haux⟩
  simp only [calls, List.mem_map, List.mem_range] at hc
  obtain ⟨j, -, rfl⟩ := hc
  rw [PRFMAC.length_three, hk, length_ctrW', XBd]

/-- **The chain on the call words of `k` and `x`**, then a fixed output machine. -/
theorem run_chain (hWF : PRF.WellFormed pF f) (hm : 0 < pF.outLen) (k x aux : List Bool)
    (hk : k.length = pF.keyLen) (haux : aux.length ≤ auxBd p pF) (Fin : Machine)
    (h : List Bool → List Bool) (hFin : Fin = fixM (stBound ℓ (XBd pF) pF.outLen (auxBd p pF)) h []) :
    (reps ℓ (XBd pF) pF.outLen (auxBd p pF) (f.machine PRF.Alg.eval) Fin ℓ).run
        (stW aux (calls pF ℓ k x) []) =
      PMF.pure (h (stW aux (calls pF ℓ k x) ((calls pF ℓ k x).map (outF (f.machine PRF.Alg.eval))))) := by
  have hG := good_calls p pF ℓ k x aux hk haux
  have hM := hM_calls pF ℓ f hWF hm k hk x
  have h0 : stW aux (calls pF ℓ k x) [] =
      stW aux (calls pF ℓ k x) (((calls pF ℓ k x).take 0).map (outF (f.machine PRF.Alg.eval))) := by
    simp
  rw [h0, run_reps ℓ (XBd pF) pF.outLen (auxBd p pF) _ _ Fin aux _ hG hM ℓ 0 (by simp [calls]),
    hFin, run_fixM_of_le _ _ (length_stW_le _ _ _ _ _ _ _ hG (by simp)
      (fun y hy => by
        simp only [List.mem_map] at hy
        obtain ⟨c, hc, rfl⟩ := hy
        exact (hM c hc).2))]

/-- **The laws of counter mode**: `ctrImpl` has the laws `IsCTRImpl` for every well-formed PRF
implementation, for parameters whose messages are at most `ℓ` whole blocks. -/
theorem isCTRImpl_ctrImpl (hWF : PRF.WellFormed pF f) (hkey : p.keyLen = pF.keyLen)
    (hv : ∀ msg, Cipher.IsMsg p msg → blocks pF.outLen msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks pF.outLen msg * pF.outLen = msg.length) :
    IsCTRImpl p pF f (ctrImpl p pF ℓ f) := by
  intro k hk
  have hk' : k.length = pF.keyLen := hk.trans hkey
  refine ⟨fun msg hM => ?_, fun x c hx hc => ?_⟩
  · have hmL := le_msgMax p hM
    have hin : (encodeTuple (Cipher.paramsWord p :: [k, msg])).length ≤ inBd p pF := by
      rw [show Cipher.paramsWord p :: [k, msg] = [Cipher.paramsWord p, k, msg] from rfl,
        PRFMAC.length_three, hk', inBd, auxBd]; omega
    unfold Cipher.enc
    rw [out1_eq_map _ Cipher.Alg.enc rfl, machine_enc, encLaw]
    by_cases hm0 : pF.outLen = 0
    · have hml : msg = [] := by
        have := hmsg msg hM; rw [hm0, Nat.mul_zero] at this
        exact List.eq_nil_of_length_eq_zero this.symm
      rw [if_pos hm0, E0, run_randM _ _ hin, PMF.map_comp]
      simp only [decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero, Function.comp_def,
        PRFMAC.dec1_encodeTuple_single]
      rw [← PMF.bind_pure_comp]
      congr 1
      funext x
      rw [hm0, show blocks 0 msg = 0 by simp [blocks], padW, PMF.pure_map]
      rfl
    · have hm : 0 < pF.outLen := Nat.pos_of_ne_zero hm0
      rw [if_neg hm0, encM, Machine.run_andThenLin, sampM, run_randM _ _ hin, PMF.bind_map,
        PMF.map_bind]
      apply Probability.PMF.bind_congr_on_support
      intro x hx
      have hxl : x.length = pF.inLen := BitString.length_of_mem_support_uniformList hx
      simp only [Function.comp_apply, sampF, decL_encodeTuple, List.getD_cons_succ,
        List.getD_cons_zero]
      rw [run_chain p pF ℓ f hWF hm k x (encodeTuple [x, msg]) hk'
        (by rw [PRFMAC.length_two, hxl, auxBd]; omega) (finEM p pF ℓ) finEF rfl, PMF.pure_map, padW_eq, PMF.pure_map]
      simp only [finEF, stW, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero,
        PRFMAC.dec1_encodeTuple_single]
      rw [xor_calls pF ℓ f k x msg _ (hv msg hM) (hmsg msg hM).symm
        (fun c hc => (hM_calls pF ℓ f hWF hm k hk' x c hc).2)]
  · have hcL := le_msgMax p hc
    have hin : (encodeTuple (Cipher.paramsWord p :: [k, encodeTuple [x, c]])).length ≤
        inBd p pF := by
      rw [show Cipher.paramsWord p :: [k, encodeTuple [x, c]] =
        [Cipher.paramsWord p, k, encodeTuple [x, c]] from rfl, PRFMAC.length_three,
        PRFMAC.length_two, hk', hx, inBd, auxBd]; omega
    unfold Cipher.dec
    rw [out1_eq_map _ Cipher.Alg.dec rfl, machine_dec, decLaw]
    by_cases hm0 : pF.outLen = 0
    · have hcl : c = [] := by
        have := hmsg c hc; rw [hm0, Nat.mul_zero] at this
        exact List.eq_nil_of_length_eq_zero this.symm
      rw [if_pos hm0, D0, run_fixM_of_le _ _ hin, PMF.pure_map]
      simp only [decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero,
        PRFMAC.dec1_encodeTuple_single]
      rw [hm0, show blocks 0 c = 0 by simp [blocks], padW, PMF.pure_map]
    · have hm : 0 < pF.outLen := Nat.pos_of_ne_zero hm0
      rw [if_neg hm0, decM, Machine.run_andThenLin, prepDM, run_fixM_of_le _ _ hin, PMF.pure_bind]
      simp only [prepDF, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero]
      rw [run_chain p pF ℓ f hWF hm k x (encodeTuple [x, c]) hk'
        (by rw [PRFMAC.length_two, hx, auxBd]; omega) (finDM p pF ℓ) finDF rfl, PMF.pure_map, padW_eq, PMF.pure_map]
      simp only [finDF, stW, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero,
        PRFMAC.dec1_encodeTuple_single]
      rw [xor_calls pF ℓ f k x c _ (hv c hc) (hmsg c hc).symm
        (fun c' hc' => (hM_calls pF ℓ f hWF hm k hk' x c' hc').2)]

end Laws

/-! ### The cost -/

section Cost

variable (p : Cipher.Params) (pF : PRF.Params) (ℓ : ℕ)

/-- The cost factor of counter mode: depends only on the parameters and `ℓ`. -/
noncomputable def ctrK : ℕ :=
  500000 * (sampM p pF ℓ).cost *
      ((500000 * blockK ℓ (XBd pF) pF.outLen (auxBd p pF)) ^ ℓ * (finEM p pF ℓ).cost) +
    500000 * (prepDM p pF ℓ).cost *
      ((500000 * blockK ℓ (XBd pF) pF.outLen (auxBd p pF)) ^ ℓ * (finDM p pF ℓ).cost) +
    (E0 p pF).cost + (D0 p pF).cost

/-- **The cost of counter mode**: `≤ ctrK · PRF.cost(f)^ℓ`. -/
theorem cost_ctrImpl_le (f : Impl PRF.sig) :
    Cipher.cost (ctrImpl p pF ℓ f) ≤ ctrK p pF ℓ * PRF.cost f ^ ℓ := by
  set M := f.machine PRF.Alg.eval with hMd
  have ec : PRF.cost f = M.cost := rfl
  have hc : Cipher.cost (ctrImpl p pF ℓ f) = ((ctrImpl p pF ℓ f).machine Cipher.Alg.enc).cost +
      ((ctrImpl p pF ℓ f).machine Cipher.Alg.dec).cost := by
    unfold Cipher.cost Machine.cost; ring
  rw [hc, machine_enc, machine_dec, ec]
  set B := (500000 * blockK ℓ (XBd pF) pF.outLen (auxBd p pF)) with hB
  have hX : 1 ≤ M.cost ^ ℓ := Nat.one_le_pow _ _ M.one_le_cost
  have hE : (if pF.outLen = 0 then E0 p pF else encM p pF ℓ M).cost ≤
      (500000 * (sampM p pF ℓ).cost * (B ^ ℓ * (finEM p pF ℓ).cost) + (E0 p pF).cost) *
        M.cost ^ ℓ := by
    split_ifs
    · exact (Nat.le_mul_of_pos_right _ hX).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · have h1 := Machine.cost_andThenLin_le_mul (sampM p pF ℓ)
        (reps ℓ (XBd pF) pF.outLen (auxBd p pF) M (finEM p pF ℓ) ℓ)
      have h2 := cost_reps_le ℓ (XBd pF) pF.outLen (auxBd p pF) M (finEM p pF ℓ) ℓ
      calc (encM p pF ℓ M).cost ≤ 500000 * (sampM p pF ℓ).cost *
            (reps ℓ (XBd pF) pF.outLen (auxBd p pF) M (finEM p pF ℓ) ℓ).cost := h1
        _ ≤ 500000 * (sampM p pF ℓ).cost * (B ^ ℓ * M.cost ^ ℓ * (finEM p pF ℓ).cost) := by
            gcongr
        _ ≤ _ := by nlinarith
  have hD : (if pF.outLen = 0 then D0 p pF else decM p pF ℓ M).cost ≤
      (500000 * (prepDM p pF ℓ).cost * (B ^ ℓ * (finDM p pF ℓ).cost) + (D0 p pF).cost) *
        M.cost ^ ℓ := by
    split_ifs
    · exact (Nat.le_mul_of_pos_right _ hX).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · have h1 := Machine.cost_andThenLin_le_mul (prepDM p pF ℓ)
        (reps ℓ (XBd pF) pF.outLen (auxBd p pF) M (finDM p pF ℓ) ℓ)
      have h2 := cost_reps_le ℓ (XBd pF) pF.outLen (auxBd p pF) M (finDM p pF ℓ) ℓ
      calc (decM p pF ℓ M).cost ≤ 500000 * (prepDM p pF ℓ).cost *
            (reps ℓ (XBd pF) pF.outLen (auxBd p pF) M (finDM p pF ℓ) ℓ).cost := h1
        _ ≤ 500000 * (prepDM p pF ℓ).cost * (B ^ ℓ * M.cost ^ ℓ * (finDM p pF ℓ).cost) := by
            gcongr
        _ ≤ _ := by nlinarith
  calc _ ≤ _ := Nat.add_le_add hE hD
    _ = ctrK p pF ℓ * M.cost ^ ℓ := by unfold ctrK; rw [← hB]; ring

end Cost

end Foundations.CTRI
