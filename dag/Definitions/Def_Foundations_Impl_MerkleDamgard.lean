import Definitions.Def_Foundations_CRHF

/-!
# The Merkle–Damgård construction over a collision resistant compression function

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 8.4 (pp. 295–298):
the Merkle–Damgård function `H_MD` derived from a compression function `h : X × Y → X`
(Fig. 8.5, p. 296), and **Theorem 8.3** (p. 297): if `h` is collision resistant then `H_MD`
is collision resistant over `({0,1}^{≤L}, X)`; for every collision finder `A` against `H_MD`
there is an elementary wrapper `B` around `A` with `CRadv[A, H_MD] = CRadv[B, h]`.

Both hash functions are instances of the primitive `CRHash` (`Def_Foundations_CRHF`), in its
system-parameter formulation: a generator `P` outputs `Λ`, and the hash is `H(Λ, ·)`. The
compression function and the Merkle–Damgård function share the system parameter `Λ`; for each
`Λ` the compression function is a function `f Λ` on the words `t ‖ m` with `|t| = n`, `|m| = ℓ`.

## The construction (Fig. 8.5), all lengths as parameters (`Params`)

* `X = {0,1}^n` (`chainLen`), `Y = {0,1}^ℓ` (`blockLen`), the initial value `IV ∈ X` (`iv`),
  messages `M ∈ {0,1}^{≤L}` (`maxLen`), the width `b` (`lenBits`) of the length field.
* **Padding block** (p. 296): `PB = 1 0…0 ‖ ⟨s⟩`, where `⟨s⟩` is the `b`-bit big-endian binary
  encoding (`binEnc`) of the number `s` of `ℓ`-bit blocks, and the run of zeros is as short as
  possible so that `|M ‖ PB|` is a multiple of `ℓ` (an extra block is added when the last block
  has no room). `pad M = M ‖ PB`; `s = numBlocks |M| = ⌈(|M| + 1 + b) / ℓ⌉`.
* `blocks` cuts the padded word into its `s` consecutive `ℓ`-bit blocks `m₁, …, m_s`;
  `chain f t₀ [m₁, …, m_s]` is `t_s` with `t_i = f (t_{i-1} ‖ m_i)`; `mdHash q f M` is
  `chain f IV (blocks (pad M))`.

**Which length `⟨s⟩` encodes.** The book says `⟨s⟩` encodes "the number of `ℓ`-bit blocks in
`M`", and the proof uses that the last blocks "contain an encoding of `u` and `v`", the numbers of
blocks of the padded messages; the SHA256 remark (p. 303) says "the number of blocks in the
message being hashed". We take `s` = the number of blocks of the padded message, which is what
the proof needs: with `s = ⌈|M|/ℓ⌉` two messages whose padded forms differ in their numbers of
blocks can carry the same `⟨s⟩` (e.g. `ℓ = 8`, `b = 4`, `|M| = 2` and `|M| = 6`), and the step
"`m_u = m'_v` implies `u = v`" of the proof fails.

**Well-formedness** (`Params.Valid`): `ℓ > 0`, `b ≤ ℓ` (the length field lies in the last block),
`|IV| = n`, and `numBlocks L < 2^b` (every message's block count fits in `b` bits: the book's
"messages to be hashed are less than `2^64` blocks long").

## The proof of Theorem 8.3, as functions

`extract q f M M'` is the book's backward scan: with `x_i = t_{i-1} ‖ m_i` the inputs of the
compression function along the chain of `M` (`inputs`) and `y_j` those of `M'`, it compares
`(x_u, y_v), (x_{u-1}, y_{v-1}), …` and returns the first pair that differs (`firstDiff`). The
combinatorial core (theorem node `Foundations.MerkleDamgard.extract_spec`) is that for distinct
messages with `mdHash q f M = mdHash q f M'` it returns `(x, y)` with `x ≠ y`,
`|x| = |y| = n + ℓ` and `f x = f y`.

## The reduction, as machines

* `hParams q k`: the compression function as a `CRHash` at `k` bits, messages `{0,1}^{n+ℓ}`,
  digests `{0,1}^n`. `mdParams q λ`: the Merkle–Damgård function at `λ` bits, messages
  `{0,1}^{≤L}`, digests `{0,1}^n`.
* `CompressesBy q k implh f`: the compression implementation's hash law is the point mass at
  `f Λ x` on its messages, for every `Λ` its generator may output.
* `IsMD q k λ implh implMD f`: `implMD` is a Merkle–Damgård implementation over `implh`: the same
  law of `Λ`, and the hash law is the point mass at `mdHash q (f Λ) M` for every `M ∈ {0,1}^{≤L}`.
* `post q g out`: the deterministic post-processing of `B`: decode `A`'s output `(M, M')`; if both
  are at most `L` bits long, output `encodeTuple [x, y]` for `extract q g M M' = some (x, y)`,
  and otherwise the empty word.
* `IsReduction q k λ implh f A B`: `B` is the book's wrapper around `A`: on its own input
  `encodeTuple [(1^k, {n+ℓ}, 1^n), Λ]` the output law of `B` is that of `A` on
  `encodeTuple [(1^λ, {0,…,L}, 1^n), Λ]`, mapped by `post q (f Λ)`.

The generic theorem `Foundations.MerkleDamgard.cr_of_reduction`: if `implh` is well-defined and
collision resistant at `k` bits, `implMD` satisfies `IsMD`, and every adversary `A` has a wrapper
`B` with `B.cost ≤ F · A.cost + c`, then `implMD` is well-defined and collision resistant at every
`λ` with `2^λ · (F + c) ≤ 2^k`. (The book's `CRadv[A, H_MD] = CRadv[B, h]` becomes
`CRadv[A, H_MD] ≤ CRadv[B, h]`, and the bits drop by `log₂ (F + c)`, the price of the wrapper in
this cost model.) The existence of the wrappers (`Foundations.MerkleDamgard.reduction_exists`)
and of a Merkle–Damgård implementation (`Foundations.MerkleDamgard.impl_exists`) are separate
theorem nodes about machines. They need `CRHash.WellDefined` of the compression implementation:
`CompressesBy` pins `f Λ` only on `(n+ℓ)`-bit words, and the chains stay on such words only if
`f Λ` has `n`-bit outputs there.

**Facts proved here.** `numBlocks_spec` (the padding fits), `blocksAux_spec`, `length_pad`,
`blocks_pad` (the padded message is `numBlocks |M|` blocks of `ℓ` bits), `chain_props` (lengths
along a chain, and the blocks are recovered from the inputs), `length_mdHash` (digests have `n`
bits).
-/

namespace Foundations

open SigabaNeo

namespace MerkleDamgard

/-- The parameters of the Merkle–Damgård construction. -/
structure Params where
  /-- `ℓ`: message blocks lie in `Y = {0,1}^ℓ`. -/
  blockLen : ℕ
  /-- `n`: chaining variables and digests lie in `X = {0,1}^n`. -/
  chainLen : ℕ
  /-- `b`: the width of the length field `⟨s⟩` of the padding block. -/
  lenBits : ℕ
  /-- The initial value `IV ∈ X`. -/
  iv : List Bool
  /-- `L`: messages lie in `{0,1}^{≤L}`. -/
  maxLen : ℕ

/-- The number of `ℓ`-bit blocks of the padded message of a message of `len` bits:
`⌈(len + 1 + b) / ℓ⌉`. -/
def numBlocks (q : Params) (len : ℕ) : ℕ :=
  (len + 1 + q.lenBits + q.blockLen - 1) / q.blockLen

/-- The `b`-bit big-endian binary encoding of `s` (bits `b-1, …, 0`). -/
def binEnc (b s : ℕ) : List Bool := (List.range b).reverse.map s.testBit

/-- The padding block of a message of `len` bits: `1 0…0 ‖ ⟨numBlocks len⟩`. -/
def padBlock (q : Params) (len : ℕ) : List Bool :=
  [true] ++ List.replicate (numBlocks q len * q.blockLen - (len + 1 + q.lenBits)) false ++
    binEnc q.lenBits (numBlocks q len)

/-- `M̂ = M ‖ PB`. -/
def pad (q : Params) (M : List Bool) : List Bool := M ++ padBlock q M.length

/-- The first `k` consecutive `ℓ`-bit pieces of a word. -/
def blocksAux (ℓ : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | k + 1, w => w.take ℓ :: blocksAux ℓ k (w.drop ℓ)

/-- The consecutive `ℓ`-bit blocks of a word. -/
def blocks (q : Params) (w : List Bool) : List (List Bool) :=
  blocksAux q.blockLen (w.length / q.blockLen) w

/-- The last chaining variable: `chain f t₀ [m₁, …, m_s] = t_s`, `t_i = f (t_{i-1} ‖ m_i)`. -/
def chain (f : List Bool → List Bool) : List Bool → List (List Bool) → List Bool
  | t, [] => t
  | t, m :: bs => chain f (f (t ++ m)) bs

/-- The inputs `t_{i-1} ‖ m_i` of the compression function along the chain, in order. -/
def inputs (f : List Bool → List Bool) : List Bool → List (List Bool) → List (List Bool)
  | _, [] => []
  | t, m :: bs => (t ++ m) :: inputs f (f (t ++ m)) bs

/-- The Merkle–Damgård function derived from the compression function `f` (Fig. 8.5). -/
def mdHash (q : Params) (f : List Bool → List Bool) (M : List Bool) : List Bool :=
  chain f q.iv (blocks q (pad q M))

/-- The first position where two lists differ, with the two entries there. -/
def firstDiff {α : Type} [DecidableEq α] : List α → List α → Option (α × α)
  | x :: xs, y :: ys => if x = y then firstDiff xs ys else some (x, y)
  | _, _ => none

/-- The backward scan of the proof of Theorem 8.3: the last position (counting from the ends of
the chains) where the inputs of the compression function differ, with those two inputs. -/
def extract (q : Params) (f : List Bool → List Bool) (M M' : List Bool) :
    Option (List Bool × List Bool) :=
  firstDiff (inputs f q.iv (blocks q (pad q M))).reverse
    (inputs f q.iv (blocks q (pad q M'))).reverse

/-- Well-formed parameters: `ℓ > 0`, the length field fits in a block, `|IV| = n`, and every
message's block count fits in `b` bits. -/
def Params.Valid (q : Params) : Prop :=
  0 < q.blockLen ∧ q.lenBits ≤ q.blockLen ∧ q.iv.length = q.chainLen ∧
    numBlocks q q.maxLen < 2 ^ q.lenBits

/-! ### The two hash functions as `CRHash` instances -/

/-- The compression function as a `CRHash` at `k` bits: messages `{0,1}^{n+ℓ}`, digests
`{0,1}^n`. -/
def hParams (q : Params) (k : ℕ) : CRHash.Params :=
  { secBits := k, msgLens := {q.chainLen + q.blockLen}, digestLen := q.chainLen }

/-- The Merkle–Damgård function as a `CRHash` at `secBits` bits: messages `{0,1}^{≤L}`, digests
`{0,1}^n`. -/
def mdParams (q : Params) (secBits : ℕ) : CRHash.Params :=
  { secBits := secBits, msgLens := Finset.range (q.maxLen + 1), digestLen := q.chainLen }

/-- The compression implementation computes `f Λ` on its messages, for every system parameter its
generator may output. -/
def CompressesBy (q : Params) (k : ℕ) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) : Prop :=
  ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ x : List Bool,
    x.length = q.chainLen + q.blockLen → CRHash.hash (hParams q k) implh Λ x = PMF.pure (f Λ x)

/-- `implMD` is a Merkle–Damgård implementation over `implh` (computing `f`): the same law of the
system parameter, and the Merkle–Damgård output law on every message of `{0,1}^{≤L}`. -/
def IsMD (q : Params) (k secBits : ℕ) (implh implMD : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) : Prop :=
  CompressesBy q k implh f ∧
    CRHash.setup (mdParams q secBits) implMD = CRHash.setup (hParams q k) implh ∧
    ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ M : List Bool, M.length ≤ q.maxLen →
      CRHash.hash (mdParams q secBits) implMD Λ M = PMF.pure (mdHash q (f Λ) M)

/-- The post-processing of the wrapper `B`: from `A`'s output `encodeTuple [M, M']` with
`|M|, |M'| ≤ L`, the pair found by the backward scan, `encodeTuple [x, y]`; otherwise the empty
word. -/
noncomputable def post (q : Params) (g : List Bool → List Bool) (out : List Bool) : List Bool :=
  match decodeArgs 2 out with
  | some [M, M'] =>
    if M.length ≤ q.maxLen ∧ M'.length ≤ q.maxLen then
      match extract q g M M' with
      | some (x, y) => encodeTuple [x, y]
      | none => []
    else []
  | _ => []

/-- `B` is the wrapper of Theorem 8.3 around `A`: on `encodeTuple [paramsWord (hParams q k), Λ]`
its output law is that of `A` on `encodeTuple [paramsWord (mdParams q secBits), Λ]`, mapped by
`post q (f Λ)`, for every system parameter the generator may output. -/
def IsReduction (q : Params) (k secBits : ℕ) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (A B : Machine) : Prop :=
  ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support,
    B.run (encodeTuple [CRHash.paramsWord (hParams q k), Λ]) =
      (A.run (encodeTuple [CRHash.paramsWord (mdParams q secBits), Λ])).map (post q (f Λ))

/-! ### Sanity checks -/

/-- The padding block of a message of `len ≤ L` bits fits: `M̂` is a whole number of blocks. -/
theorem numBlocks_spec (q : Params) (hℓ : 0 < q.blockLen) (len : ℕ) :
    len + 1 + q.lenBits ≤ numBlocks q len * q.blockLen := by
  unfold numBlocks
  have h := Nat.lt_div_mul_add (a := len + 1 + q.lenBits + q.blockLen - 1) hℓ
  omega

/-- Cutting a word of `k · ℓ` bits: `k` blocks of `ℓ` bits whose concatenation is the word. -/
theorem blocksAux_spec (ℓ : ℕ) : ∀ (k : ℕ) (w : List Bool), w.length = k * ℓ →
    (blocksAux ℓ k w).flatten = w ∧ (∀ m ∈ blocksAux ℓ k w, m.length = ℓ) ∧
      (blocksAux ℓ k w).length = k
  | 0, w, h => by
    have : w = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    simp [blocksAux]
  | k + 1, w, h => by
    have hd : (w.drop ℓ).length = k * ℓ := by rw [List.length_drop, h, Nat.succ_mul]; omega
    obtain ⟨h1, h2, h3⟩ := blocksAux_spec ℓ k (w.drop ℓ) hd
    refine ⟨?_, ?_, ?_⟩
    · simp only [blocksAux, List.flatten_cons, h1, List.take_append_drop]
    · intro m hm
      simp only [blocksAux, List.mem_cons] at hm
      rcases hm with rfl | hm
      · rw [List.length_take, h, Nat.succ_mul]; omega
      · exact h2 m hm
    · simp [blocksAux, h3]

theorem length_binEnc (b s : ℕ) : (binEnc b s).length = b := by simp [binEnc]

theorem length_pad (q : Params) (hℓ : 0 < q.blockLen) (M : List Bool) :
    (pad q M).length = numBlocks q M.length * q.blockLen := by
  have h := numBlocks_spec q hℓ M.length
  simp only [pad, padBlock, List.length_append, List.length_singleton, List.length_replicate,
    length_binEnc]
  omega

/-- The blocks of a padded message: `numBlocks |M|` blocks of `ℓ` bits, concatenating to `M̂`. -/
theorem blocks_pad (q : Params) (hℓ : 0 < q.blockLen) (M : List Bool) :
    (blocks q (pad q M)).flatten = pad q M ∧
      (∀ m ∈ blocks q (pad q M), m.length = q.blockLen) ∧
      (blocks q (pad q M)).length = numBlocks q M.length := by
  have hl := length_pad q hℓ M
  have hdiv : (pad q M).length / q.blockLen = numBlocks q M.length := by
    rw [hl, Nat.mul_div_cancel _ hℓ]
  unfold blocks
  rw [hdiv]
  exact blocksAux_spec _ _ _ hl

theorem length_inputs (f : List Bool → List Bool) : ∀ (t : List Bool)
    (bs : List (List Bool)), (inputs f t bs).length = bs.length
  | _, [] => rfl
  | t, b :: bs => by simp [inputs, length_inputs f _ bs]

/-- Along a chain from an `n`-bit value through `ℓ`-bit blocks, with `f` mapping `(n+ℓ)`-bit
words to `n`-bit words: the last value has `n` bits, every input has `n + ℓ` bits, and dropping
the chaining part of the inputs gives back the blocks. -/
theorem chain_props {n ℓ : ℕ} (f : List Bool → List Bool)
    (hf : ∀ x : List Bool, x.length = n + ℓ → (f x).length = n) :
    ∀ (bs : List (List Bool)) (t : List Bool), t.length = n → (∀ m ∈ bs, m.length = ℓ) →
      (chain f t bs).length = n ∧ (∀ x ∈ inputs f t bs, x.length = n + ℓ) ∧
        (inputs f t bs).map (List.drop n) = bs
  | [], t, ht, _ => ⟨ht, by simp [inputs], rfl⟩
  | m :: bs, t, ht, hb => by
    have hm : m.length = ℓ := hb m (by simp)
    have htm : (t ++ m).length = n + ℓ := by simp [ht, hm]
    obtain ⟨h1, h2, h3⟩ := chain_props f hf bs (f (t ++ m)) (hf _ htm)
      (fun m' hm' => hb m' (by simp [hm']))
    refine ⟨h1, ?_, ?_⟩
    · intro x hx
      simp only [inputs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact htm
      · exact h2 x hx
    · simp only [inputs, List.map_cons, h3, List.drop_left' ht]

/-- The Merkle–Damgård digest has `n` bits. -/
theorem length_mdHash (q : Params) (hq : q.Valid) (f : List Bool → List Bool)
    (hf : ∀ x : List Bool, x.length = q.chainLen + q.blockLen → (f x).length = q.chainLen)
    (M : List Bool) : (mdHash q f M).length = q.chainLen :=
  (chain_props f hf _ q.iv hq.2.2.1 (blocks_pad q hq.1 M).2.1).1

/-- A toy instance (`ℓ = 4`, `n = 2`, `b = 2`, `L = 1`) is well formed. -/
example : Params.Valid { blockLen := 4, chainLen := 2, lenBits := 2, iv := [false, false], maxLen := 1 } := by
  refine ⟨by decide, by decide, rfl, by decide⟩

end MerkleDamgard

end Foundations
