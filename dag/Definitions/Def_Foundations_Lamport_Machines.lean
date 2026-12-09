import Definitions.Def_Foundations_PRFMAC_Machines
import Definitions.Def_Foundations_Impl_Lamport

/-!
# Lamport's signature over a one-way function as explicit machines

Boneh–Shoup (v0.6), Section 14.1 (pp. 584–585): `G` samples `x₀, …, x_{2v−1} ←R {0,1}^n` and
outputs `pk = ⟨f(xᵢ)⟩`, `sk = ⟨xᵢ⟩`; `S(sk, m)` reveals `x_{pos i mᵢ}`; `V(pk, m, σ)` applies `f`
to the `v` entries of `σ` and compares them with the selected entries of `pk`. This file builds,
for **any** implementation `g` of `Foundations.IterOneWay` computing `f` (`Lamport.Computes`) with
`|f(x)| = n` on `{0,1}^n`, machines with these laws and a cost polynomial in that of `g`.

## Why not `Lamport.IsLamport` with a linear cost

The theorem node `Foundations.Lamport.impl_exists` asks for the laws `IsLamport` with
`cost ≤ C · cost g`. Two obstacles, the first fatal:

1. **`IsLamport` cannot hold for `v ≥ 1`.** Its `V` law quantifies over **every** public key
   `⟨ys⟩` of `2v` entries, of arbitrary lengths. A machine runs `time` steps, so its output law
   depends only on the first `time + 1` bits of its input `encodeTuple [pw, ⟨ys⟩, m, σ]`. Take
   `v = 1`, `m = 1` (so `V` compares `f(σ₀)` with `y₁`), `y₀` longer than `V`'s clock, and two
   public keys that differ only in `y₁` (one equal to `f(σ₀)`, one not): `V` sees the same prefix
   on both, but `verifyOut` accepts one and rejects the other. So no implementation has the laws
   `IsLamport` with `v ≥ 1`, and the node is false (its formal disproof needs the input-locality
   of machines, which neither the core nor this DAG provides yet).
2. **A linear cost needs a loop.** `G` runs `g` `2v` times and `V` runs it `v` times. The only
   composition of explicit machines available (`Machine.andThenLin`, `Carry.onFirst`) puts the two
   stages on disjoint tapes, so its description (a table over all tape symbols, `3^tapes` rows)
   multiplies: `cost ≤ 500000 · cost M₁ · cost M₂`. A chain of `2v` calls costs
   `≤ K^{2v} · cost(g)^{2v}`. A linear bound needs a combinator that reuses `g`'s tapes for every
   call (a loop around `Carry.onFirst`, or inlining `g` as an oracle handler), not built here.

## The corrected laws (`IsLamportN`)

`IsLamportN p f impl`: the laws of `G` and `S` as in `IsLamport`, and the law of `V` on the public
keys `G` outputs: `⟨xs.map f⟩` for `xs` of `2v` words of `n` bits (`isLamportN_of_isLamport`).
These are the only public keys at which the security proof of `Def_Foundations_Impl_Lamport`
(`forge_le`, `correct_of_isLamport`) uses `V`. With `|f(x)| = n` every word a machine reads is then
at most a fixed length (depending on `λ, k, n, v`), except `σ`, the last input variable, which a
machine may cut.

## The machines (`lamportImpl`, for `n ≥ 1`)

All glue machines are fixed (`Glue.fixM`, `Glue.randM`, `Def_Foundations_PRFMAC_Machines`): they
depend on `λ, k, n, v` only. A *state* is the word
`stW aux xs ys = ⟨⟨pwF, x_{|ys|}⟩, ⟨aux, ⟨xs⟩, ⟨ys⟩⟩⟩` (the next call to `g` first, the data carried
along second).

* `block G = Carry.onFirst G nB ⨟ stepM`: `g` on the next `x`, then `stepM` appends `dec1 w = f(x)`
  to `ys` (`run_block_st`: one step of the chain).
* `reps Fin j`: `j` blocks, then `Fin` (`run_reps`: from `ys = []` to `ys = xs.map f`).
* `G = sampM ⨟ reps finGM (2v)`: `sampM` draws `2vn` fair coins and cuts them into `xs`
  (`uniformList_chunks`); `finGM` outputs `⟨⟨ys⟩, ⟨xs⟩⟩`.
* `S`: the fixed machine of `selectKeys`.
* `V = prepVM ⨟ reps finVM v`: `prepVM` decodes `σ` into `v` words of `n` bits (or flags it
  invalid, also when the input is too long for its table) and puts the selected public-key
  entries in `aux`; `finVM` accepts iff `σ` was valid and `ys` equals them.
* For `n = 0` (`f(x) = []`): fixed machines for `G` and `V`.

**Main results.** `isLamportN_lamportImpl` and `cost_lamportImpl_le`:
`Signature.cost ≤ lamportC · IterOneWay.cost g ^ (2v)`, `lamportC` depending only on `λ, k, n, v`.
-/

set_option linter.deprecated false

namespace Foundations.Lamport

open SigabaNeo Cslib Turing Glue

/-! ### The corrected laws -/

/-- **The laws of the Lamport scheme at the honest public keys**: `G` and `S` as in `IsLamport`;
`V(⟨xs.map f⟩, m, σ)` is `verifyOut` for every `xs` of `2v` words of `n` bits. -/
def IsLamportN (p : Params) (f : List Bool → List Bool) (impl : Impl Signature.sig) : Prop :=
  Signature.keyGen (sigParams p) impl =
      (uniformWords p.len (2 * p.msgLen)).map (fun xs => (encodeTuple (xs.map f), encodeTuple xs)) ∧
    (∀ xs : List (List Bool), xs.length = 2 * p.msgLen → (∀ x ∈ xs, x.length = p.len) →
      ∀ m : List Bool, m.length = p.msgLen →
        Signature.sign (sigParams p) impl (encodeTuple xs) m =
          PMF.pure (encodeTuple (selectKeys xs m))) ∧
    (∀ xs : List (List Bool), xs.length = 2 * p.msgLen → (∀ x ∈ xs, x.length = p.len) →
      ∀ m σ : List Bool, m.length = p.msgLen →
        Signature.verify (sigParams p) impl (encodeTuple (xs.map f)) m σ =
          PMF.pure (verifyOut p.len f (xs.map f) m σ))

/-- `IsLamport` implies `IsLamportN`. -/
theorem isLamportN_of_isLamport (p : Params) (f : List Bool → List Bool)
    (impl : Impl Signature.sig) (h : IsLamport p f impl) : IsLamportN p f impl :=
  ⟨h.1, h.2.1, fun xs hxs _ m σ hm => h.2.2 (xs.map f) (by simp [hxs]) m σ hm⟩

/-! ### Words -/

/-- The first `N` blocks of `n` bits of a word. -/
def chunks (n : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | N + 1, w => w.take n :: chunks n N (w.drop n)

/-- **`N` uniform words** are the blocks of `N · n` fair coins. -/
theorem uniformList_chunks (n : ℕ) :
    ∀ N : ℕ, (BitString.uniformList (N * n)).map (chunks n N) = uniformWords n N
  | 0 => by simp [chunks, uniformWords]
  | N + 1 => by
    rw [show (N + 1) * n = n + N * n by ring, BitString.uniformList_add, PMF.map_bind,
      uniformWords]
    apply Probability.PMF.bind_congr_on_support
    intro l hl
    have hlen := BitString.length_of_mem_support_uniformList hl
    rw [← uniformList_chunks n N, PMF.map_comp, PMF.map_comp]
    congr 1
    funext r
    simp [chunks, List.take_left' hlen, List.drop_left' hlen]

theorem uniformWords_zero (N : ℕ) : uniformWords 0 N = PMF.pure (List.replicate N []) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [uniformWords, ih, uniformWord, BitString.uniformList_zero, PMF.pure_bind, PMF.pure_map]
    rfl

theorem decodeArgs_length {v : ℕ} {σ : List Bool} {ss : List (List Bool)}
    (h : decodeArgs v σ = some ss) : ss.length = v := by
  unfold decodeArgs at h
  split_ifs at h with hc
  · cases h; exact (Classical.choose_spec hc).1

theorem decodeArgs_spec {v : ℕ} {σ : List Bool} {ss : List (List Bool)}
    (h : decodeArgs v σ = some ss) : encodeTuple ss = σ := by
  unfold decodeArgs at h
  split_ifs at h with hc
  · cases h; exact (Classical.choose_spec hc).2

/-! ### The state words and the chain of calls -/

section Chain

variable (p : Params) (k : ℕ)

/-- The encoded parameters of the one-way function. -/
def owPw : List Bool := IterOneWay.paramsWord (owParams k p.len)

/-- The encoded parameters of the signature scheme. -/
def sigPw : List Bool := Signature.paramsWord (sigParams p)

/-- **A state**: the next call `⟨pwF, x_{|ys|}⟩` first, then `⟨aux, ⟨xs⟩, ⟨ys⟩⟩`. -/
def stW (aux : List Bool) (xs ys : List (List Bool)) : List Bool :=
  encodeTuple [encodeTuple [owPw p k, xs.getD ys.length []],
    encodeTuple [aux, encodeTuple xs, encodeTuple ys]]

/-- The bound on `aux`. -/
def auxBound : ℕ := 2 * p.msgLen * (2 * p.len + 1) + 4

/-- The bound on the carried data `⟨aux, ⟨xs⟩, ⟨ys⟩⟩`. -/
def restBound : ℕ := 2 * auxBound p + 4 * (2 * p.msgLen * (2 * p.len + 1)) + 3

/-- The bound on the states (the inputs of `onFirst` and of the final machines). -/
def stBound : ℕ := 2 * (2 * (owPw p k).length + 2 * p.len + 2) + 2 * restBound p + 2

/-- The bound on the inputs of the step. -/
def stepBound : ℕ := 2 * (2 * p.len + 1) + 2 * restBound p + 2

/-- The step: from `⟨w, ⟨aux, ⟨xs⟩, ⟨ys⟩⟩⟩` to `stW aux xs (ys ++ [dec1 w])`. -/
noncomputable def stepF (y : List Bool) : List Bool :=
  stW p k ((decL ((decL y).getD 1 [])).getD 0 []) (decL ((decL ((decL y).getD 1 [])).getD 1 []))
    (decL ((decL ((decL y).getD 1 [])).getD 2 []) ++ [StreamCipher.dec1 ((decL y).getD 0 [])])

/-- The fixed machine of the step. -/
noncomputable def stepM : Machine := fixM (stepBound p) (stepF p k) []

/-- **A block**: one call of `G` on the first word of a state, then the step. -/
noncomputable def block (G : Machine) : Machine :=
  (Carry.onFirst G (stBound p k)).andThenLin (stepM p k)

/-- **`j` blocks, then `Fin`.** -/
noncomputable def reps (G Fin : Machine) : ℕ → Machine
  | 0 => Fin
  | j + 1 => (block p k G).andThenLin (reps G Fin j)

/-- A state is *good*: `xs` holds at most `2v` words of `n` bits, `aux` is short. -/
structure Good (aux : List Bool) (xs : List (List Bool)) : Prop where
  len : xs.length ≤ 2 * p.msgLen
  words : ∀ x ∈ xs, x.length = p.len
  aux : aux.length ≤ auxBound p

theorem length_rest_le (aux : List Bool) (xs ys : List (List Bool)) (hG : Good p aux xs)
    (hys : ys.length ≤ xs.length) (hy : ∀ y ∈ ys, y.length = p.len) :
    (encodeTuple [aux, encodeTuple xs, encodeTuple ys]).length ≤ restBound p := by
  have h1 := length_encodeTuple_eq xs p.len hG.words
  have h2 := length_encodeTuple_eq ys p.len hy
  have h3 := hG.aux
  have h4 := hG.len
  rw [PRFMAC.length_three, h1, h2, restBound]
  have : ys.length * (2 * p.len + 1) ≤ 2 * p.msgLen * (2 * p.len + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have : xs.length * (2 * p.len + 1) ≤ 2 * p.msgLen * (2 * p.len + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem length_stW_le (aux : List Bool) (xs ys : List (List Bool)) (hG : Good p aux xs)
    (hys : ys.length ≤ xs.length) (hy : ∀ y ∈ ys, y.length = p.len) :
    (stW p k aux xs ys).length ≤ stBound p k := by
  have hr := length_rest_le p aux xs ys hG hys hy
  have hx : (xs.getD ys.length []).length ≤ p.len := by
    by_cases h : ys.length < xs.length
    · rw [List.getD_eq_getElem _ _ h]; exact (hG.words _ (List.getElem_mem h)).le
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  rw [stW, PRFMAC.length_two, PRFMAC.length_two, stBound]
  omega

/-- The run of a block on a state word `⟨u, r⟩`. -/
theorem run_block (G : Machine) (u r : List Bool)
    (hlen : (encodeTuple [u, r]).length ≤ stBound p k) :
    (block p k G).run (encodeTuple [u, r]) =
      (G.run u).bind (fun w => (stepM p k).run (encodeTuple [w, r])) := by
  rw [block, Machine.run_andThenLin, encodeTuple_two u r,
    Carry.run_onFirst _ _ _ _ (by rwa [← encodeTuple_two]), PMF.bind_map]
  rfl

variable (g : Impl IterOneWay.sig) (f : List Bool → List Bool)

/-- The output words of `g` on `x ∈ {0,1}^n`, for `n ≥ 1`: `frame (f x)`. -/
theorem out_g (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hn : 0 < p.len)
    (x : List Bool) (hx : x.length = p.len) (w : List Bool)
    (hw : w ∈ ((g.machine IterOneWay.Alg.eval).run (encodeTuple [owPw p k, x])).support) :
    w = MultiTapeTM.frame (f x) := by
  have he : IterOneWay.eval (owParams k p.len) g x =
      ((g.machine IterOneWay.Alg.eval).run (encodeTuple [owPw p k, x])).map StreamCipher.dec1 :=
    out1_eq_map g IterOneWay.Alg.eval rfl _ _
  have hd : StreamCipher.dec1 w = f x := by
    have hm : StreamCipher.dec1 w ∈ (IterOneWay.eval (owParams k p.len) g x).support := by
      rw [he]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    rw [hf x hx, PMF.support_pure] at hm
    exact hm
  rw [← hd]
  refine StreamCipher.frame_dec1 w ?_
  rw [hd]; intro h; have := hfl x hx; rw [h] at this; simp at this; omega

/-- **One block**: from `ys = (xs.take i).map f` to `(xs.take (i + 1)).map f`. -/
theorem run_block_st (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hn : 0 < p.len)
    (aux : List Bool) (xs : List (List Bool)) (hG : Good p aux xs) (i : ℕ) (hi : i < xs.length) :
    (block p k (g.machine IterOneWay.Alg.eval)).run (stW p k aux xs ((xs.take i).map f)) =
      PMF.pure (stW p k aux xs ((xs.take (i + 1)).map f)) := by
  have hli : ((xs.take i).map f).length = i := by simp; omega
  have hxi : xs.getD i [] = xs[i] := List.getD_eq_getElem _ _ hi
  have hwx : xs[i].length = p.len := hG.words _ (List.getElem_mem hi)
  have hys : ∀ y ∈ (xs.take i).map f, y.length = p.len := by
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hfl x (hG.words x (List.mem_of_mem_take hx))
  have hlen := length_stW_le p k aux xs _ hG (by rw [hli]; omega) hys
  rw [stW] at hlen ⊢
  rw [run_block p k _ _ _ hlen, hli, hxi]
  rw [show PMF.pure (stW p k aux xs ((xs.take (i + 1)).map f)) =
      ((g.machine IterOneWay.Alg.eval).run (encodeTuple [owPw p k, xs[i]])).bind
        (fun _ => PMF.pure (stW p k aux xs ((xs.take (i + 1)).map f))) from
      (PMF.bind_const _ _).symm]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hw' := out_g p k g f hf hfl hn xs[i] hwx w hw
  have hrest := length_rest_le p aux xs ((xs.take i).map f) hG (by rw [hli]; omega) hys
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
theorem run_reps (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hn : 0 < p.len)
    (Fin : Machine) (aux : List Bool) (xs : List (List Bool)) (hG : Good p aux xs) :
    ∀ j i, i + j = xs.length →
      (reps p k (g.machine IterOneWay.Alg.eval) Fin j).run (stW p k aux xs ((xs.take i).map f)) =
        Fin.run (stW p k aux xs (xs.map f))
  | 0, i, h => by
    rw [reps, show i = xs.length by omega, List.take_length]
  | j + 1, i, h => by
    rw [reps, Machine.run_andThenLin, run_block_st p k g f hf hfl hn aux xs hG i (by omega),
      PMF.pure_bind]
    exact run_reps hf hfl hn Fin aux xs hG j (i + 1) (by omega)

end Chain

/-! ### The machines -/

section Machines

variable (p : Params) (k : ℕ)

/-! #### `G` -/

/-- The sampling: `2vn` fair coins cut into `xs`, the initial state. -/
def sampF (_ w : List Bool) : List Bool :=
  stW p k [] (chunks p.len (2 * p.msgLen) w) []

/-- The fixed randomized machine of the sampling. -/
noncomputable def sampM : Machine :=
  randM (2 * (sigPw p).length + 1) (2 * p.msgLen * p.len) (sampF p k) []

/-- The output of `G` from the final state: `⟨⟨ys⟩, ⟨xs⟩⟩`. -/
noncomputable def finGF (y : List Bool) : List Bool :=
  encodeTuple [encodeTuple (decL ((decL ((decL y).getD 1 [])).getD 2 [])),
    (decL ((decL y).getD 1 [])).getD 1 []]

/-- The fixed machine of the output of `G`. -/
noncomputable def finGM : Machine := fixM (stBound p k) finGF []

/-- **The machine of `G`** (`n ≥ 1`): the sampling, `2v` blocks, the output. -/
noncomputable def genM (G : Machine) : Machine :=
  (sampM p k).andThenLin (reps p k G (finGM p k) (2 * p.msgLen))

/-- The output of `G` for `n = 0`. -/
def gen0W : List Bool :=
  encodeTuple [encodeTuple (List.replicate (2 * p.msgLen) []),
    encodeTuple (List.replicate (2 * p.msgLen) [])]

/-- **The machine of `G` for `n = 0`**: a fixed machine. -/
noncomputable def gen0M : Machine := fixM 0 (fun _ => gen0W p) (gen0W p)

/-! #### `S` -/

/-- The bound on the inputs of `S`. -/
def signBound : ℕ :=
  2 * (sigPw p).length + 2 * (2 * p.msgLen * (2 * p.len + 1)) + 2 * p.msgLen + 3

/-- `S`: `encodeTuple [pw, ⟨xs⟩, m] ↦ ⟨⟨selectKeys xs m⟩⟩`. -/
noncomputable def signF (x : List Bool) : List Bool :=
  encodeTuple [encodeTuple (selectKeys (decL ((decL x).getD 1 [])) ((decL x).getD 2 []))]

/-- **The machine of `S`**: a fixed machine. -/
noncomputable def signLM : Machine := fixM (signBound p) signF []

/-! #### `V` -/

/-- The entries of the public key a signature on `m` must open. -/
def targets (ys : List (List Bool)) (m : List Bool) : List (List Bool) :=
  (List.range p.msgLen).map fun i => ys.getD (pos i (m.getD i false)) []

/-- `σ` encodes `v` words of `n` bits. -/
def ValidSig (σ : List Bool) : Prop :=
  ∃ ss, decodeArgs p.msgLen σ = some ss ∧ ∀ s ∈ ss, s.length = p.len

/-- `v` words of `n` bits, for the calls of an invalid signature. -/
def dummy : List (List Bool) := List.replicate p.msgLen (List.replicate p.len false)

/-- The data `V` carries along: the validity flag and the targets. -/
def auxV (b : Bool) (t : List (List Bool)) : List Bool := encodeTuple [[b], encodeTuple t]

open Classical in
/-- The preparation of `V`: decode `σ`, compute the targets. -/
noncomputable def prepVF (x : List Bool) : List Bool :=
  if ValidSig p ((decL x).getD 3 []) then
    stW p k (auxV true (targets p (decL ((decL x).getD 1 [])) ((decL x).getD 2 [])))
      ((decodeArgs p.msgLen ((decL x).getD 3 [])).getD []) []
  else stW p k (auxV false (targets p (decL ((decL x).getD 1 [])) ((decL x).getD 2 []))) (dummy p) []

/-- The bound on the inputs of the preparation of `V` (and of `V` for `n = 0`). -/
def prepVBound : ℕ :=
  2 * (sigPw p).length + 2 * (2 * p.msgLen * (2 * p.len + 1)) + 2 * p.msgLen +
    2 * (p.msgLen * (2 * p.len + 1)) + 4

/-- The fixed machine of the preparation of `V`. -/
noncomputable def prepVM : Machine :=
  fixM (prepVBound p) (prepVF p k) (stW p k (auxV false []) (dummy p) [])

/-- The decision of `V` from the final state: valid and `ys` equal to the targets. -/
noncomputable def finVF (y : List Bool) : List Bool :=
  encodeTuple [[decide ((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 0 [] = [true] ∧
    decL ((decL ((decL y).getD 1 [])).getD 2 []) =
      decL ((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 1 []))]]

/-- The fixed machine of the decision of `V`. -/
noncomputable def finVM : Machine := fixM (stBound p k) finVF []

/-- **The machine of `V`** (`n ≥ 1`): the preparation, `v` blocks, the decision. -/
noncomputable def verM (G : Machine) : Machine :=
  (prepVM p k).andThenLin (reps p k G (finVM p k) p.msgLen)

/-- `V` for `n = 0`: `verifyOut` with `f = []`. -/
noncomputable def ver0F (x : List Bool) : List Bool :=
  encodeTuple [verifyOut 0 (fun _ => []) (decL ((decL x).getD 1 [])) ((decL x).getD 2 [])
    ((decL x).getD 3 [])]

/-- **The machine of `V` for `n = 0`**: a fixed machine. -/
noncomputable def ver0M : Machine := fixM (prepVBound p) ver0F (encodeTuple [[false]])

/-! #### Determinism -/

theorem deterministic_reps (G Fin : Machine) (hG : G.Deterministic) (hF : Fin.Deterministic) :
    ∀ j, (reps p k G Fin j).Deterministic
  | 0 => hF
  | j + 1 => Carry.deterministic_andThenLin _ _
      (Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst G hG _)
        (deterministic_fixM _ _ _))
      (deterministic_reps G Fin hG hF j)

end Machines

/-! ### The implementation -/

section Impl

variable (p : Params) (k : ℕ)

/-- **Lamport's scheme over `g` as an implementation.** -/
noncomputable def lamportImpl (g : Impl IterOneWay.sig) : Impl Signature.sig where
  machine a :=
    if a = Signature.Alg.keyGen then
      (if p.len = 0 then gen0M p else genM p k (g.machine IterOneWay.Alg.eval))
    else if a = Signature.Alg.sign then signLM p
    else (if p.len = 0 then ver0M p else verM p k (g.machine IterOneWay.Alg.eval))
  deterministic a ha := by
    have hdG := g.deterministic IterOneWay.Alg.eval rfl
    have h1 : a ≠ Signature.Alg.keyGen := by
      intro h; subst h; simp [Signature.sig, Signature.Alg.keyGen] at ha
    have h2 : a ≠ Signature.Alg.sign := by
      intro h; subst h; simp [Signature.sig, Signature.Alg.sign, Signature.Alg.keyGen] at ha
    simp only [h1, h2, if_false]
    split_ifs
    · exact deterministic_fixM _ _ _
    · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
        (deterministic_reps p k _ _ hdG (deterministic_fixM _ _ _) _)

/-- The two output variables of an algorithm with two outputs. -/
theorem out2_eq_map {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig) (a : Alg)
    (h : (sig a).outputs.length = 2) (pw : List Bool) (xs : List (List Bool)) :
    out2 impl a pw xs = ((impl.machine a).run (encodeTuple (pw :: xs))).map
      (fun w => ((decodeTuple 2 w).getD 0 [], (decodeTuple 2 w).getD 1 [])) := by
  simp only [out2, Impl.run, PMF.map_comp, h]
  rfl

theorem decodeTuple_two (a b : List Bool) : decodeTuple 2 (encodeTuple [a, b]) = [a, b] :=
  decodeTuple_encodeTuple [a, b]

theorem sign_ne_keyGen : Signature.Alg.sign ≠ Signature.Alg.keyGen := by
  simp [Signature.Alg.sign, Signature.Alg.keyGen]

theorem verify_ne_keyGen : Signature.Alg.verify ≠ Signature.Alg.keyGen := by
  simp [Signature.Alg.verify, Signature.Alg.keyGen]

theorem verify_ne_sign : Signature.Alg.verify ≠ Signature.Alg.sign := by
  simp [Signature.Alg.verify, Signature.Alg.sign]

variable (g : Impl IterOneWay.sig) (f : List Bool → List Bool)

/-- **The law of `G`.** -/
theorem keyGen_lamportImpl (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) :
    Signature.keyGen (sigParams p) (lamportImpl p k g) =
      (uniformWords p.len (2 * p.msgLen)).map
        (fun xs => (encodeTuple (xs.map f), encodeTuple xs)) := by
  unfold Signature.keyGen
  rw [out2_eq_map _ _ (by simp [Signature.sig])]
  simp only [lamportImpl, if_true]
  by_cases h0 : p.len = 0
  · have hf0 : f [] = [] := List.length_eq_zero_iff.mp (by rw [hfl [] (by simp [h0]), h0])
    simp only [h0, if_true]
    rw [gen0M, run_fixM, PMF.pure_map, uniformWords_zero, PMF.pure_map, List.map_replicate,
      hf0]
    simp [cut, gen0W, decodeTuple_two]
  · have hn : 0 < p.len := Nat.pos_of_ne_zero h0
    simp only [h0, if_false]
    rw [genM, Machine.run_andThenLin, sampM, run_randM _ _ (by rw [Tape.Prog.encodeTuple_single, Tape.Prog.length_frame]; exact le_rfl),
      show (fun w => sampF p k (encodeTuple [Signature.paramsWord (sigParams p)]) w) =
        (fun xs => stW p k [] xs []) ∘ chunks p.len (2 * p.msgLen) from rfl,
      ← PMF.map_comp, uniformList_chunks, PMF.bind_map]
    have hrun : ∀ xs ∈ (uniformWords p.len (2 * p.msgLen)).support,
        ((reps p k (g.machine IterOneWay.Alg.eval) (finGM p k) (2 * p.msgLen)).run ∘
          (fun xs => stW p k [] xs [])) xs =
        PMF.pure (encodeTuple [encodeTuple (xs.map f), encodeTuple xs]) := by
      intro xs hxs
      obtain ⟨hlen, hw⟩ := mem_support_uniformWords hxs
      have hG : Good p [] xs := ⟨by omega, hw, by simp⟩
      have hr := run_reps p k g f hf hfl hn (finGM p k) [] xs hG (2 * p.msgLen) 0 (by omega)
      simp only [List.take_zero, List.map_nil] at hr
      have hys : ∀ y ∈ xs.map f, y.length = p.len := by
        intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hfl x (hw x hx)
      rw [Function.comp_apply, hr, finGM, run_fixM_of_le _ _
        (length_stW_le p k [] xs _ hG (by simp) hys)]
      simp [finGF, stW]
    rw [Probability.PMF.bind_congr_on_support _ _ _ hrun, PMF.map_bind]
    simp only [PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext xs
    simp [decodeTuple_two]

/-- **The law of `S`.** -/
theorem sign_lamportImpl (xs : List (List Bool)) (hxs : xs.length = 2 * p.msgLen)
    (hw : ∀ x ∈ xs, x.length = p.len) (m : List Bool) (hm : m.length = p.msgLen) :
    Signature.sign (sigParams p) (lamportImpl p k g) (encodeTuple xs) m =
      PMF.pure (encodeTuple (selectKeys xs m)) := by
  unfold Signature.sign
  rw [out1_eq_map _ _ (by simp [Signature.sig, Signature.Alg.sign, Signature.Alg.keyGen])]
  simp only [lamportImpl, sign_ne_keyGen, if_false, if_true]
  have hl := length_encodeTuple_eq xs p.len hw
  rw [signLM, run_fixM_of_le _ _ (by rw [PRFMAC.length_three, hl, hxs, hm, signBound, sigPw]),
    PMF.pure_map]
  simp [signF, PRFMAC.dec1_encodeTuple_single]

/-- The verification condition through the decoded signature. -/
theorem accepts_iff (n : ℕ) (f : List Bool → List Bool) (ys : List (List Bool)) (m σ : List Bool)
    (hm : m.length = p.msgLen) :
    Accepts n f ys m σ ↔ ∃ ss, decodeArgs p.msgLen σ = some ss ∧ (∀ s ∈ ss, s.length = n) ∧
      ss.map f = targets p ys m := by
  constructor
  · rintro ⟨ss, hd, hall⟩
    rw [hm] at hd hall
    have hl := decodeArgs_length hd
    refine ⟨ss, hd, fun s hs => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
      have := (hall i (by omega)).1
      rwa [List.getD_eq_getElem _ _ hi] at this
    · refine List.ext_getElem (by simp [targets, hl]) fun i h1 h2 => ?_
      have hi : i < ss.length := by simpa using h1
      have := (hall i (by omega)).2
      rw [List.getD_eq_getElem _ _ hi] at this
      simp [targets, this]
  · rintro ⟨ss, hd, hw, hmap⟩
    have hl := decodeArgs_length hd
    refine ⟨ss, by rw [hm]; exact hd, fun i hi => ?_⟩
    rw [hm] at hi
    have hi' : i < ss.length := by omega
    rw [List.getD_eq_getElem _ _ hi']
    refine ⟨hw _ (List.getElem_mem hi'), ?_⟩
    have := congrArg (fun l => l.getD i []) hmap
    rw [getD_map_of_lt f hi', List.getD_eq_getElem _ _ hi'] at this
    rw [this]
    simp [targets, List.getD_eq_getElem?_getD, hi]

theorem length_targets (ys : List (List Bool)) (m : List Bool) :
    (targets p ys m).length = p.msgLen := by simp [targets]

theorem targets_words (ys : List (List Bool)) (hys : ys.length = 2 * p.msgLen)
    (hy : ∀ y ∈ ys, y.length = p.len) (m : List Bool) :
    ∀ t ∈ targets p ys m, t.length = p.len := by
  intro t ht
  simp only [targets, List.mem_map, List.mem_range] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  have hp : pos i (m.getD i false) < ys.length := hys ▸ pos_lt _ hi
  rw [List.getD_eq_getElem _ _ hp]
  exact hy _ (List.getElem_mem hp)

/-- An accepted input is short. -/
theorem length_le_of_accepts (n : ℕ) (hn : n = p.len) (f : List Bool → List Bool)
    (ys : List (List Bool)) (hys : ys.length = 2 * p.msgLen) (hy : ∀ y ∈ ys, y.length = p.len)
    (m σ : List Bool) (hm : m.length = p.msgLen) (hA : Accepts n f ys m σ) :
    (encodeTuple [sigPw p, encodeTuple ys, m, σ]).length ≤ prepVBound p := by
  obtain ⟨ss, hd, hw, -⟩ := (accepts_iff p n f ys m σ hm).mp hA
  rw [← decodeArgs_spec hd, PRFMAC.length_four, length_encodeTuple_eq ys p.len hy,
    length_encodeTuple_eq ss p.len (fun s hs => hn ▸ hw s hs), decodeArgs_length hd, hys, hm,
    prepVBound]

theorem verifyOut_eq_true (n : ℕ) (f : List Bool → List Bool) (ys : List (List Bool))
    (m σ : List Bool) (h : Accepts n f ys m σ) : verifyOut n f ys m σ = [true] := by
  simp [verifyOut, h]

theorem verifyOut_eq_false (n : ℕ) (f : List Bool → List Bool) (ys : List (List Bool))
    (m σ : List Bool) (h : ¬ Accepts n f ys m σ) : verifyOut n f ys m σ = [false] := by
  simp [verifyOut, h]

/-- **The run of `V`** (`n ≥ 1`) on public keys of `2v` words of `n` bits. -/
theorem run_verM (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hn : 0 < p.len)
    (ys : List (List Bool)) (hys : ys.length = 2 * p.msgLen) (hy : ∀ y ∈ ys, y.length = p.len)
    (m σ : List Bool) (hm : m.length = p.msgLen) :
    (verM p k (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p, encodeTuple ys, m, σ]) =
      PMF.pure (encodeTuple [verifyOut p.len f ys m σ]) := by
  have hT := targets_words p ys hys hy m
  have hTl := length_encodeTuple_eq _ p.len hT
  rw [length_targets] at hTl
  have haux : ∀ (b : Bool) (T : List (List Bool)), (∀ t ∈ T, t.length = p.len) →
      T.length ≤ p.msgLen → (auxV b T).length ≤ auxBound p := by
    intro b T hT' hTl'
    have h1 := length_encodeTuple_eq _ p.len hT'
    have h2 : T.length * (2 * p.len + 1) ≤ p.msgLen * (2 * p.len + 1) :=
      Nat.mul_le_mul_right _ hTl'
    rw [auxV, PRFMAC.length_two, h1, auxBound]
    simp only [List.length_singleton]
    nlinarith
  have hfin : ∀ (aux : List Bool) (xs : List (List Bool)), Good p aux xs →
      (verM p k (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p, encodeTuple ys, m, σ]) =
        (reps p k (g.machine IterOneWay.Alg.eval) (finVM p k) p.msgLen).run (stW p k aux xs []) →
      xs.length = p.msgLen →
      (verM p k (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p, encodeTuple ys, m, σ]) =
        PMF.pure (finVF (stW p k aux xs (xs.map f))) := by
    intro aux xs hG he hxl
    have hr := run_reps p k g f hf hfl hn (finVM p k) aux xs hG p.msgLen 0 (by omega)
    simp only [List.take_zero, List.map_nil] at hr
    have hys' : ∀ y ∈ xs.map f, y.length = p.len := by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact hfl x (hG.words x hx)
    rw [he, hr, finVM, run_fixM_of_le _ _ (length_stW_le p k aux xs _ hG (by simp) hys')]
  by_cases hv : ValidSig p σ
  · obtain ⟨ss, hd, hw⟩ := hv
    have hsl := decodeArgs_length hd
    have hx : (encodeTuple [sigPw p, encodeTuple ys, m, σ]).length ≤ prepVBound p := by
      rw [← decodeArgs_spec hd, PRFMAC.length_four, length_encodeTuple_eq ys p.len hy,
        length_encodeTuple_eq ss p.len hw, hsl, hys, hm, prepVBound]
    have hG : Good p (auxV true (targets p ys m)) ss :=
      ⟨by omega, hw, haux true _ hT (by rw [length_targets])⟩
    rw [hfin _ ss hG ?_ hsl]
    · congr 1
      by_cases hmap : ss.map f = targets p ys m
      · rw [verifyOut_eq_true _ _ _ _ _ ((accepts_iff p p.len f ys m σ hm).mpr ⟨ss, hd, hw, hmap⟩)]
        simp [finVF, stW, auxV, hmap]
      · rw [verifyOut_eq_false _ _ _ _ _ (fun hA => by
          obtain ⟨ss', hd', -, hmap'⟩ := (accepts_iff p p.len f ys m σ hm).mp hA
          rw [hd] at hd'; cases hd'; exact hmap hmap')]
        simp [finVF, stW, auxV, hmap]
    · rw [verM, Machine.run_andThenLin, prepVM, run_fixM_of_le _ _ hx, PMF.pure_bind]
      congr 1
      simp only [prepVF]
      split_ifs with hc
      · simp only [decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ, hd]
        rfl
      · exfalso; apply hc
        simp only [decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨ss, hd, hw⟩
  · have hnA : ¬ Accepts p.len f ys m σ := fun hA => by
      obtain ⟨ss, hd, hw, -⟩ := (accepts_iff p p.len f ys m σ hm).mp hA
      exact hv ⟨ss, hd, hw⟩
    obtain ⟨T, hT', hTl', hP⟩ : ∃ T : List (List Bool), (∀ t ∈ T, t.length = p.len) ∧
        T.length ≤ p.msgLen ∧ (prepVM p k).run (encodeTuple [sigPw p, encodeTuple ys, m, σ]) =
          PMF.pure (stW p k (auxV false T) (dummy p) []) := by
      by_cases hx : (encodeTuple [sigPw p, encodeTuple ys, m, σ]).length ≤ prepVBound p
      · refine ⟨targets p ys m, hT, by rw [length_targets], ?_⟩
        rw [prepVM, run_fixM_of_le _ _ hx]
        congr 1
        simp only [prepVF]
        split_ifs with hc
        · exfalso
          simp only [decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ] at hc
          exact hv hc
        · simp only [decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ]
      · refine ⟨[], by simp, by simp, ?_⟩
        rw [prepVM, run_fixM, cut, if_neg hx]
    have hG : Good p (auxV false T) (dummy p) :=
      ⟨by simp only [dummy, List.length_replicate]; omega, by simp [dummy], haux false T hT' hTl'⟩
    rw [hfin _ _ hG (by rw [verM, Machine.run_andThenLin, hP, PMF.pure_bind]) (by simp [dummy]),
      verifyOut_eq_false _ _ _ _ _ hnA]
    simp [finVF, stW, auxV]

/-- **The run of `V` for `n = 0`.** -/
theorem run_ver0M (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len)
    (h0 : p.len = 0) (ys : List (List Bool)) (hys : ys.length = 2 * p.msgLen)
    (hy : ∀ y ∈ ys, y.length = p.len) (m σ : List Bool) (hm : m.length = p.msgLen) :
    (ver0M p).run (encodeTuple [sigPw p, encodeTuple ys, m, σ]) =
      PMF.pure (encodeTuple [verifyOut p.len f ys m σ]) := by
  have hf0 : ∀ x : List Bool, x.length = 0 → f x = [] := fun x hx =>
    List.length_eq_zero_iff.mp (by rw [hfl x (by omega), h0])
  have hiff : Accepts p.len f ys m σ ↔ Accepts 0 (fun _ => []) ys m σ := by
    rw [h0]
    constructor
    · rintro ⟨ss, hd, h⟩
      exact ⟨ss, hd, fun i hi => ⟨(h i hi).1, by rw [← (h i hi).2, hf0 _ (h i hi).1]⟩⟩
    · rintro ⟨ss, hd, h⟩
      exact ⟨ss, hd, fun i hi => ⟨(h i hi).1, by rw [hf0 _ (h i hi).1]; exact (h i hi).2⟩⟩
  rw [ver0M, run_fixM, cut]
  split_ifs with hx
  · congr 1
    simp only [ver0F, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hA : Accepts p.len f ys m σ
    · rw [verifyOut_eq_true _ _ _ _ _ hA, verifyOut_eq_true _ _ _ _ _ (hiff.mp hA)]
    · rw [verifyOut_eq_false _ _ _ _ _ hA,
        verifyOut_eq_false _ _ _ _ _ (fun h => hA (hiff.mpr h))]
  · rw [verifyOut_eq_false _ _ _ _ _ (fun hA =>
      hx (length_le_of_accepts p p.len rfl f ys hys hy m σ hm hA))]

/-- **The law of `V`.** -/
theorem verify_lamportImpl (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len)
    (ys : List (List Bool)) (hys : ys.length = 2 * p.msgLen) (hy : ∀ y ∈ ys, y.length = p.len)
    (m σ : List Bool) (hm : m.length = p.msgLen) :
    Signature.verify (sigParams p) (lamportImpl p k g) (encodeTuple ys) m σ =
      PMF.pure (verifyOut p.len f ys m σ) := by
  unfold Signature.verify
  rw [out1_eq_map _ _ (by simp [Signature.sig, Signature.Alg.verify, Signature.Alg.sign,
    Signature.Alg.keyGen])]
  simp only [lamportImpl, verify_ne_keyGen, verify_ne_sign, if_false]
  have e : Signature.paramsWord (sigParams p) = sigPw p := rfl
  rw [e]
  split_ifs with h0
  · rw [run_ver0M p f hfl h0 ys hys hy m σ hm, PMF.pure_map, PRFMAC.dec1_encodeTuple_single]
  · rw [run_verM p k g f hf hfl (Nat.pos_of_ne_zero h0) ys hys hy m σ hm, PMF.pure_map,
      PRFMAC.dec1_encodeTuple_single]

/-- **The implementation has the corrected Lamport laws.** -/
theorem isLamportN_lamportImpl (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) :
    IsLamportN p f (lamportImpl p k g) := by
  refine ⟨keyGen_lamportImpl p k g f hf hfl, fun xs hxs hw m hm => ?_,
    fun xs hxs hw m σ hm => ?_⟩
  · exact sign_lamportImpl p k g xs hxs hw m hm
  · refine verify_lamportImpl p k g f hf hfl _ (by simp [hxs]) (fun y hy => ?_) m σ hm
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hfl x (hw x hx)

end Impl

/-! ### Cost -/

section Cost

variable (p : Params) (k : ℕ)

/-- The cost factor of a block, per unit of cost of `G`. -/
noncomputable def blockK : ℕ := 500000 * Carry.onFirstFactor (stBound p k) * (stepM p k).cost

theorem cost_block_le (G : Machine) : (block p k G).cost ≤ blockK p k * G.cost := by
  have h1 := Machine.cost_andThenLin_le_mul (Carry.onFirst G (stBound p k)) (stepM p k)
  have h2 := Carry.cost_onFirst_le G (stBound p k)
  calc (block p k G).cost ≤ 500000 * (Carry.onFirst G (stBound p k)).cost * (stepM p k).cost := h1
    _ ≤ 500000 * (Carry.onFirstFactor (stBound p k) * G.cost) * (stepM p k).cost := by gcongr
    _ = blockK p k * G.cost := by unfold blockK; ring

/-- **The cost of `j` blocks**: `(500000 · blockK · cost G)^j · cost Fin`. -/
theorem cost_reps_le (G Fin : Machine) :
    ∀ j, (reps p k G Fin j).cost ≤ (500000 * blockK p k) ^ j * G.cost ^ j * Fin.cost
  | 0 => by simp [reps]
  | j + 1 => by
    have h1 := Machine.cost_andThenLin_le_mul (block p k G) (reps p k G Fin j)
    have h2 := cost_block_le p k G
    have h3 := cost_reps_le G Fin j
    calc (reps p k G Fin (j + 1)).cost
        ≤ 500000 * (block p k G).cost * (reps p k G Fin j).cost := h1
      _ ≤ 500000 * (blockK p k * G.cost) *
          ((500000 * blockK p k) ^ j * G.cost ^ j * Fin.cost) := by gcongr
      _ = (500000 * blockK p k) ^ (j + 1) * G.cost ^ (j + 1) * Fin.cost := by ring

/-- The cost factor of the Lamport implementation: depends only on `λ, k, n, v`. -/
noncomputable def lamportC : ℕ :=
  500000 * (sampM p k).cost * ((500000 * blockK p k) ^ (2 * p.msgLen) * (finGM p k).cost) +
    500000 * (prepVM p k).cost * ((500000 * blockK p k) ^ p.msgLen * (finVM p k).cost) +
    (signLM p).cost + (gen0M p).cost + (ver0M p).cost

/-- **The cost of the Lamport implementation**: `lamportC · cost(g)^{2v}`. -/
theorem cost_lamportImpl_le (g : Impl IterOneWay.sig) :
    Signature.cost (lamportImpl p k g) ≤ lamportC p k * IterOneWay.cost g ^ (2 * p.msgLen) := by
  set G := g.machine IterOneWay.Alg.eval with hG
  have ec : IterOneWay.cost g = G.cost := rfl
  rw [ec]
  set c := G.cost with hc
  have hc1 : 1 ≤ c := G.one_le_cost
  set X := c ^ (2 * p.msgLen) with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ hc1
  have hvX : c ^ p.msgLen ≤ X := Nat.pow_le_pow_right hc1 (by omega)
  set A1 := 500000 * (sampM p k).cost * ((500000 * blockK p k) ^ (2 * p.msgLen) * (finGM p k).cost)
  set A2 := 500000 * (prepVM p k).cost * ((500000 * blockK p k) ^ p.msgLen * (finVM p k).cost)
  set A3 := (signLM p).cost
  set A4 := (gen0M p).cost
  set A5 := (ver0M p).cost
  have e : Signature.cost (lamportImpl p k g) =
      ((lamportImpl p k g).machine Signature.Alg.keyGen).cost +
        ((lamportImpl p k g).machine Signature.Alg.sign).cost +
        ((lamportImpl p k g).machine Signature.Alg.verify).cost := by
    simp only [Signature.cost, Machine.cost]; ring
  have hGen : ((lamportImpl p k g).machine Signature.Alg.keyGen).cost ≤ (A1 + A4) * X := by
    simp only [lamportImpl, if_true]
    split_ifs
    · calc (gen0M p).cost ≤ A4 * X := Nat.le_mul_of_pos_right _ hX1
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have h1 := Machine.cost_andThenLin_le_mul (sampM p k)
        (reps p k G (finGM p k) (2 * p.msgLen))
      have h2 := cost_reps_le p k G (finGM p k) (2 * p.msgLen)
      calc (genM p k G).cost ≤ 500000 * (sampM p k).cost *
            (reps p k G (finGM p k) (2 * p.msgLen)).cost := h1
        _ ≤ 500000 * (sampM p k).cost * ((500000 * blockK p k) ^ (2 * p.msgLen) * c ^ (2 * p.msgLen) *
            (finGM p k).cost) := by gcongr
        _ = A1 * X := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hSig : ((lamportImpl p k g).machine Signature.Alg.sign).cost ≤ A3 * X := by
    simp only [lamportImpl, sign_ne_keyGen, if_false, if_true]
    exact Nat.le_mul_of_pos_right _ hX1
  have hVer : ((lamportImpl p k g).machine Signature.Alg.verify).cost ≤ (A2 + A5) * X := by
    simp only [lamportImpl, verify_ne_keyGen, verify_ne_sign, if_false]
    split_ifs
    · calc (ver0M p).cost ≤ A5 * X := Nat.le_mul_of_pos_right _ hX1
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have h1 := Machine.cost_andThenLin_le_mul (prepVM p k) (reps p k G (finVM p k) p.msgLen)
      have h2 := cost_reps_le p k G (finVM p k) p.msgLen
      calc (verM p k G).cost ≤ 500000 * (prepVM p k).cost *
            (reps p k G (finVM p k) p.msgLen).cost := h1
        _ ≤ 500000 * (prepVM p k).cost * ((500000 * blockK p k) ^ p.msgLen * c ^ p.msgLen *
            (finVM p k).cost) := by gcongr
        _ ≤ 500000 * (prepVM p k).cost * ((500000 * blockK p k) ^ p.msgLen * X *
            (finVM p k).cost) := by gcongr
        _ = A2 * X := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hsum : (A1 + A4) * X + A3 * X + (A2 + A5) * X = lamportC p k * X := by
    simp only [lamportC, A1, A2, A3, A4, A5]; ring
  rw [e]
  omega

end Cost

end Foundations.Lamport
