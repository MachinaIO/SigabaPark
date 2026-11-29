import Definitions.Def_Foundations_CRHF
import Definitions.Def_Foundations_ADS

/-!
# The Merkle tree authenticated data structure over a collision resistant hash function

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 8.9 (pp. 320–324):
the Merkle tree hash `H` derived from a hash function `h` (Fig. 8.12, p. 321), Merkle proofs
(the siblings of the nodes on the path from a leaf to the root, (8.16)), the authenticated data
structure scheme `(H, P, V)` they form (Section 8.9.1, Definition 8.3, p. 323), and
**Theorem 8.8** (p. 324): if `h` is collision resistant then the Merkle tree scheme is a secure
authenticated data structure scheme (Attack Game 8.2). The book's proof refers to Exercise 8.9;
the argument formalized here is the standard one: two accepting proofs of different items at the
same position give two chains of hash inputs from two leaves to the same root, and the topmost
place where the chains' inputs differ is a collision of `h`.

The hash function is an instance of the primitive `CRHash` (`Def_Foundations_CRHF`) in its
system-parameter formulation (`Λ ←R P`, `h = H(Λ, ·)`), and the scheme an instance of `ADS`
(`Def_Foundations_ADS`), whose generator `S` has the same law; for each `Λ` the hash function is a
function `f Λ` on words.

## The construction, all lengths as parameters (`Params`)

* Data items `X = {0,1}^a` (`itemLen`), digests `Y = {0,1}^t` (`digestLen`), `n = 2^d` leaves
  (`depth = d`; the book assumes `n` is a power of two). The inputs of `h` are the items (`a`
  bits) and the pairs of digests `l ‖ r` (`2t` bits): the `CRHash` message space is
  `{0,1}^a ∪ {0,1}^{2t}` (`hParams`).
* `root g d T`: the Merkle tree hash of `T = (x₁, …, x_{2^d})` (Fig. 8.12): `g x₁` at depth `0`,
  and `g (root(left half) ‖ root(right half))` at depth `d + 1`.
* Positions: the book's `i ∈ {1, …, n}` is the word `1^i` (`ADS`); internally `j = i − 1`, whose
  bit `ℓ` (`Nat.testBit j ℓ`) says whether the node at height `ℓ` on the path is a right child.
* `path g d T j`: the Merkle proof of leaf `j`, the siblings from the leaf up to the root (the
  book's `(y₄, y₉, y₁₄)` for `x₃` in Fig. 8.12). It is sent as `encodeTuple` of the `d` siblings.
* `climb g j ℓ z [s_ℓ, …]`: the verifier's recomputation (8.16): starting from the value `z` at
  height `ℓ`, hash `z ‖ s` (left child) or `s ‖ z` (right child, bit `ℓ` of `j` set) with each
  sibling in turn. `climbInputs` lists the inputs of `h` along the way.
* `verifyB q g iw x y π`: accept iff `iw = 1^i` with `1 ≤ i ≤ 2^d`, `|x| = a`, `|y| = t`, `π`
  decodes to `d` siblings of `t` bits each, and `climb g (i − 1) 0 (g x) siblings = y`.

## The proof of Theorem 8.8, as functions

`extract g j x x' ss ss'` compares the two chains of inputs of `h`,
`x, u₁, …, u_d` and `x', u'₁, …, u'_d`, and returns the topmost pair that differs (`lastDiff`).
The combinatorial core (theorem node `Foundations.MerkleTree.extract_spec`): if `x ≠ x'` are items,
the siblings have `t` bits, and both chains reach the same root, `extract` returns a pair
`(u, v)` with `u ≠ v`, both of `a` or `2t` bits, and `g u = g v`.

## The reduction

* `CompressesBy q k implh f`: on the messages of `hParams q k` the hash law of `implh` is the
  point mass at `f Λ x`, for every `Λ` its generator may output.
* `IsMT q k λ implh implADS f`: `implADS` is a Merkle tree implementation over `implh`: the same
  law of the system parameter, `H(Λ, T) = root (f Λ) d T` on data sets, the honest proofs
  `P(Λ, i, xᵢ, T) = encodeTuple (path (f Λ) d T (i − 1))`, and `V(Λ, ·) = verifyB q (f Λ)` on
  every input.
* `post q g out`: the deterministic post-processing of the collision finder `B`: decode `A`'s
  output `(y, 1^i, x, π, x', π')`, decode both proofs into `d` siblings, and, if the output is
  well formed (`WellFormed`: digest, position, items and siblings of the right lengths), output
  `encodeTuple [u, v]` for `extract g (i − 1) x x' ss ss' = some (u, v)`; otherwise the empty word.
  Only the two climbs are recomputed: `2(d + 1)` evaluations of `h`, not the whole tree.
* `IsReduction q k λ implh f A B`: `B`'s output law on `encodeTuple [(1^k, {a, 2t}, 1^t), Λ]` is
  `A`'s on `encodeTuple [(1^λ, 1^n, 1^a, 1^t), Λ]` mapped by `post q (f Λ)`.

The generic theorem (`Foundations.MerkleTree.secure_of_reduction`): if `implh` is well-defined
and collision resistant at `k` bits, `implADS` satisfies `IsMT`, and every adversary `A` has a
wrapper `B` with `B.cost ≤ F · A.cost + c`, then `implADS` is correct and secure at every `λ` with
`2^λ · (F + c) ≤ 2^k`. The reduction is tight in the advantage, `ADSadv[A] ≤ CRadv[B]`; the bits
drop only by `log₂ (F + c)`, the price of the wrapper machine.

**Facts proved here.** `climb_append`, `climb_congr` (the climb reads only bits `ℓ, …` of `j`),
`length_root` and `length_path` (digests have `t` bits, proofs have `d` siblings of `t` bits),
`climb_path` (**correctness of Merkle proofs**: the honest proof of leaf `j` climbs to the root),
`decodeArgs_encodeTuple`, `verifyB_honest`.
-/

namespace Foundations

open SigabaNeo

namespace MerkleTree

/-- The parameters of the Merkle tree scheme. -/
structure Params where
  /-- `d`: the tree has `n = 2^d` leaves. -/
  depth : ℕ
  /-- `a`: data items lie in `X = {0,1}^a`. -/
  itemLen : ℕ
  /-- `t`: digests (outputs of `h`) lie in `Y = {0,1}^t`. -/
  digestLen : ℕ

/-- One step up the tree: the input of `h` at a node whose child on the path holds `z` and whose
other child holds `s`; `b` says whether the child on the path is the right one. -/
def up (b : Bool) (z s : List Bool) : List Bool := if b then s ++ z else z ++ s

/-- The verifier's climb (8.16): from the value `z` at height `ℓ`, hash with the siblings in
turn; bit `ℓ` of `j` says whether the node at height `ℓ` is a right child. -/
def climb (g : List Bool → List Bool) (j : ℕ) : ℕ → List Bool → List (List Bool) → List Bool
  | _, z, [] => z
  | l, z, s :: ss => climb g j (l + 1) (g (up (j.testBit l) z s)) ss

/-- The inputs of `h` along the climb, from the bottom up. -/
def climbInputs (g : List Bool → List Bool) (j : ℕ) :
    ℕ → List Bool → List (List Bool) → List (List Bool)
  | _, _, [] => []
  | l, z, s :: ss => up (j.testBit l) z s :: climbInputs g j (l + 1) (g (up (j.testBit l) z s)) ss

/-- The Merkle tree hash of `2^d` items (Fig. 8.12). -/
def root (g : List Bool → List Bool) : ℕ → List (List Bool) → List Bool
  | 0, T => g (T.getD 0 [])
  | d + 1, T => g (root g d (T.take (2 ^ d)) ++ root g d (T.drop (2 ^ d)))

/-- The Merkle proof of leaf `j` (`0 ≤ j < 2^d`): the siblings on its path, from the bottom up. -/
def path (g : List Bool → List Bool) : ℕ → List (List Bool) → ℕ → List (List Bool)
  | 0, _, _ => []
  | d + 1, T, j =>
    if j < 2 ^ d then path g d (T.take (2 ^ d)) j ++ [root g d (T.drop (2 ^ d))]
    else path g d (T.drop (2 ^ d)) (j - 2 ^ d) ++ [root g d (T.take (2 ^ d))]

/-- `iw` is a position: the word `1^i` with `1 ≤ i ≤ 2^d`. -/
def IsPosW (q : Params) (iw : List Bool) : Prop :=
  iw = unary iw.length ∧ 1 ≤ iw.length ∧ iw.length ≤ 2 ^ q.depth

/-- The verifier: accept iff the position, item and digest are well formed, the proof decodes to
`d` siblings of `t` bits, and the climb from `g x` reaches `y`. -/
noncomputable def verifyB (q : Params) (g : List Bool → List Bool) (iw x y π : List Bool) :
    Bool := by
  classical
  exact match decodeArgs q.depth π with
    | some ss => decide (IsPosW q iw ∧ x.length = q.itemLen ∧ y.length = q.digestLen ∧
        (∀ s ∈ ss, s.length = q.digestLen) ∧ climb g (iw.length - 1) 0 (g x) ss = y)
    | none => false

/-- The topmost position where two lists differ, with the two entries there. -/
def lastDiff {α : Type} [DecidableEq α] : List α → List α → Option (α × α)
  | x :: xs, y :: ys =>
    match lastDiff xs ys with
    | some p => some p
    | none => if x = y then none else some (x, y)
  | _, _ => none

/-- The extraction of the proof of Theorem 8.8: the topmost pair of differing inputs of `h` along
the two chains from the leaves `x` and `x'` (position `j`, siblings `ss` and `ss'`). -/
def extract (g : List Bool → List Bool) (j : ℕ) (x x' : List Bool) (ss ss' : List (List Bool)) :
    Option (List Bool × List Bool) :=
  lastDiff (x :: climbInputs g j 0 (g x) ss) (x' :: climbInputs g j 0 (g x') ss')

/-! ### The two primitives as instances -/

/-- The hash function `h` as a `CRHash` at `k` bits: messages `{0,1}^a ∪ {0,1}^{2t}` (items and
pairs of digests), digests `{0,1}^t`. -/
def hParams (q : Params) (k : ℕ) : CRHash.Params :=
  { secBits := k, msgLens := {q.itemLen, 2 * q.digestLen}, digestLen := q.digestLen }

/-- The Merkle tree scheme as an `ADS` at `secBits` bits: `n = 2^d` items of `a` bits, digests
`{0,1}^t`. -/
def adsParams (q : Params) (secBits : ℕ) : ADS.Params :=
  { secBits := secBits, size := 2 ^ q.depth, itemLen := q.itemLen, digestLen := q.digestLen }

/-- The implementation of `h` computes `f Λ` on its messages, for every system parameter its
generator may output. -/
def CompressesBy (q : Params) (k : ℕ) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) : Prop :=
  ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ x : List Bool,
    (x.length = q.itemLen ∨ x.length = 2 * q.digestLen) →
      CRHash.hash (hParams q k) implh Λ x = PMF.pure (f Λ x)

/-- `implADS` is a Merkle tree implementation over `implh` (computing `f`): the same law of the
system parameter; the Merkle tree hash on data sets; the honest Merkle proofs; and the verifier
`verifyB` on every input. -/
def IsMT (q : Params) (k secBits : ℕ) (implh : Impl CRHash.sig) (implADS : Impl ADS.sig)
    (f : List Bool → List Bool → List Bool) : Prop :=
  CompressesBy q k implh f ∧
    ADS.setup (adsParams q secBits) implADS = CRHash.setup (hParams q k) implh ∧
    (∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ T : List (List Bool),
      ADS.IsDataSet (adsParams q secBits) T →
        ADS.hash (adsParams q secBits) implADS Λ T = PMF.pure (root (f Λ) q.depth T) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ q.depth →
          ADS.prove (adsParams q secBits) implADS Λ i (T.getD (i - 1) []) T =
            PMF.pure (encodeTuple (path (f Λ) q.depth T (i - 1)))) ∧
    ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ iw x y π : List Bool,
      ADS.verify (adsParams q secBits) implADS Λ iw x y π = PMF.pure (verifyB q (f Λ) iw x y π)

/-- `A`'s output is well formed: a `t`-bit digest, a position, two items, and two proofs of `d`
siblings of `t` bits. -/
def WellFormed (q : Params) (y iw x x' : List Bool) (ss ss' : List (List Bool)) : Prop :=
  y.length = q.digestLen ∧ IsPosW q iw ∧ x.length = q.itemLen ∧ x'.length = q.itemLen ∧
    (∀ s ∈ ss, s.length = q.digestLen) ∧ ∀ s ∈ ss', s.length = q.digestLen

open Classical in
/-- The post-processing of the collision finder `B`: from `A`'s output
`encodeTuple [y, 1^i, x, π, x', π']`, decode both proofs; if the output is well formed, output the
pair found by `extract`; otherwise the empty word. -/
noncomputable def post (q : Params) (g : List Bool → List Bool) (out : List Bool) : List Bool :=
  match decodeArgs 6 out with
  | some [y, iw, x, π, x', π'] =>
    match decodeArgs q.depth π, decodeArgs q.depth π' with
    | some ss, some ss' =>
      if WellFormed q y iw x x' ss ss' then
        match extract g (iw.length - 1) x x' ss ss' with
        | some (u, v) => encodeTuple [u, v]
        | none => []
      else []
    | _, _ => []
  | _ => []

/-- `B` is the collision finder of Theorem 8.8 around the ADS adversary `A`: on
`encodeTuple [paramsWord (hParams q k), Λ]` its output law is that of `A` on
`encodeTuple [paramsWord (adsParams q secBits), Λ]`, mapped by `post q (f Λ)`, for every system
parameter the generator may output. -/
def IsReduction (q : Params) (k secBits : ℕ) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (A B : Machine) : Prop :=
  ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support,
    B.run (encodeTuple [CRHash.paramsWord (hParams q k), Λ]) =
      (A.run (encodeTuple [ADS.paramsWord (adsParams q secBits), Λ])).map (post q (f Λ))

/-! ### Facts about the construction -/

section Facts

variable (g : List Bool → List Bool)

theorem climb_append (j : ℕ) : ∀ (ss ss' : List (List Bool)) (l : ℕ) (z : List Bool),
    climb g j l z (ss ++ ss') = climb g j (l + ss.length) (climb g j l z ss) ss'
  | [], ss', l, z => by simp [climb]
  | s :: ss, ss', l, z => by
    simp only [List.cons_append, climb, List.length_cons]
    rw [climb_append j ss ss' (l + 1)]
    congr 1
    omega

/-- The climb reads only the bits `l, l + 1, …` of the position. -/
theorem climb_congr (j j' : ℕ) : ∀ (ss : List (List Bool)) (l : ℕ) (z : List Bool),
    (∀ i, l ≤ i → i < l + ss.length → j.testBit i = j'.testBit i) →
    climb g j l z ss = climb g j' l z ss
  | [], _, _, _ => rfl
  | s :: ss, l, z, h => by
    simp only [climb]
    rw [h l le_rfl (by simp)]
    exact climb_congr j j' ss (l + 1) _ fun i h1 h2 => h i (by omega) (by simp at h2 ⊢; omega)

theorem length_path : ∀ (d : ℕ) (T : List (List Bool)) (j : ℕ), (path g d T j).length = d
  | 0, _, _ => rfl
  | d + 1, T, j => by
    simp only [path]
    split_ifs <;> simp [length_path d]

variable (a t : ℕ) (hf : ∀ w : List Bool, (w.length = a ∨ w.length = 2 * t) → (g w).length = t)
include hf

/-- The Merkle tree hash of `2^d` items of `a` bits has `t` bits. -/
theorem length_root : ∀ (d : ℕ) (T : List (List Bool)), T.length = 2 ^ d →
    (∀ x ∈ T, x.length = a) → (root g d T).length = t
  | 0, T, hl, hx => by
    simp only [pow_zero] at hl
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    exact hf _ (Or.inl (hx x (by simp)))
  | d + 1, T, hl, hx => by
    have h1 := length_root d (T.take (2 ^ d)) (by rw [List.length_take, hl, pow_succ]; omega)
      (fun x hm => hx x (List.mem_of_mem_take hm))
    have h2 := length_root d (T.drop (2 ^ d)) (by rw [List.length_drop, hl, pow_succ]; omega)
      (fun x hm => hx x (List.mem_of_mem_drop hm))
    exact hf _ (Or.inr (by simp [h1, h2]; omega))

/-- The siblings of a Merkle proof have `t` bits. -/
theorem length_mem_path : ∀ (d : ℕ) (T : List (List Bool)) (j : ℕ), T.length = 2 ^ d →
    (∀ x ∈ T, x.length = a) → ∀ s ∈ path g d T j, s.length = t
  | 0, _, _, _, _ => by simp [path]
  | d + 1, T, j, hl, hx => by
    have hl1 : (T.take (2 ^ d)).length = 2 ^ d := by rw [List.length_take, hl, pow_succ]; omega
    have hl2 : (T.drop (2 ^ d)).length = 2 ^ d := by rw [List.length_drop, hl, pow_succ]; omega
    have hx1 : ∀ x ∈ T.take (2 ^ d), x.length = a := fun x hm => hx x (List.mem_of_mem_take hm)
    have hx2 : ∀ x ∈ T.drop (2 ^ d), x.length = a := fun x hm => hx x (List.mem_of_mem_drop hm)
    intro s hs
    simp only [path] at hs
    split_ifs at hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact length_mem_path d _ j hl1 hx1 s hs
      · rw [List.mem_singleton.mp hs]; exact length_root g a t hf d _ hl2 hx2
    · rcases List.mem_append.mp hs with hs | hs
      · exact length_mem_path d _ _ hl2 hx2 s hs
      · rw [List.mem_singleton.mp hs]; exact length_root g a t hf d _ hl1 hx1

omit hf in
/-- **Correctness of Merkle proofs**: the honest proof of leaf `j < 2^d` climbs from `g x_j` to
the root. -/
theorem climb_path : ∀ (d : ℕ) (T : List (List Bool)) (j : ℕ), T.length = 2 ^ d → j < 2 ^ d →
    climb g j 0 (g (T.getD j [])) (path g d T j) = root g d T
  | 0, T, j, _, hj => by
    have : j = 0 := by simpa using hj
    subst this
    rfl
  | d + 1, T, j, hl, hj => by
    have hl1 : (T.take (2 ^ d)).length = 2 ^ d := by rw [List.length_take, hl, pow_succ]; omega
    have hl2 : (T.drop (2 ^ d)).length = 2 ^ d := by rw [List.length_drop, hl, pow_succ]; omega
    simp only [path]
    split_ifs with hjd
    · rw [climb_append, length_path, Nat.zero_add]
      have hT : T.getD j [] = (T.take (2 ^ d)).getD j [] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hjd]
      rw [hT, climb_path d _ j hl1 hjd]
      simp [climb, up, Nat.testBit_lt_two_pow hjd, root]
    · rw [climb_append, length_path, Nat.zero_add]
      obtain ⟨j', rfl⟩ : ∃ j', j = 2 ^ d + j' := ⟨j - 2 ^ d, by omega⟩
      have hj' : j' < 2 ^ d := by rw [pow_succ] at hj; omega
      have e : 2 ^ d + j' - 2 ^ d = j' := by omega
      rw [e]
      have hT : T.getD (2 ^ d + j') [] = (T.drop (2 ^ d)).getD j' [] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hT, climb_congr g (2 ^ d + j') j' _ 0 _ (fun i _ hi => by
          rw [length_path] at hi
          rw [Nat.testBit_two_pow_add_gt (by omega)]),
        climb_path d _ _ hl2 hj']
      have hb : (2 ^ d + j').testBit d = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj']
        rfl
      simp [climb, up, hb, root]

end Facts

/-- Decoding the encoding of a tuple of `n` words. -/
theorem decodeArgs_encodeTuple (xs : List (List Bool)) :
    decodeArgs xs.length (encodeTuple xs) = some xs := by
  have h : ∃ ys : List (List Bool), ys.length = xs.length ∧ encodeTuple ys = encodeTuple xs :=
    ⟨xs, rfl, rfl⟩
  unfold decodeArgs
  rw [dif_pos h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)

/-- A decoded tuple has the requested number of words. -/
theorem length_of_decodeArgs {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : xs.length = n ∧ encodeTuple xs = w := by
  unfold decodeArgs at h
  split_ifs at h with hex
  rw [Option.some.injEq] at h
  rw [← h]
  exact Classical.choose_spec hex

/-- **The honest proof is accepted.** -/
theorem verifyB_honest (q : Params) (g : List Bool → List Bool)
    (hf : ∀ w : List Bool, (w.length = q.itemLen ∨ w.length = 2 * q.digestLen) →
      (g w).length = q.digestLen)
    (T : List (List Bool)) (hl : T.length = 2 ^ q.depth) (hx : ∀ x ∈ T, x.length = q.itemLen)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ q.depth) :
    verifyB q g (unary i) (T.getD (i - 1) []) (root g q.depth T)
      (encodeTuple (path g q.depth T (i - 1))) = true := by
  have hd := decodeArgs_encodeTuple (path g q.depth T (i - 1))
  rw [length_path] at hd
  have hmem : T.getD (i - 1) [] ∈ T := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  unfold verifyB
  simp only [hd, decide_eq_true_eq]
  refine ⟨⟨by simp [unary], by simp [unary, hi1], by simp [unary, hi2]⟩,
    hx _ hmem, length_root g q.itemLen q.digestLen hf _ _ hl hx,
    length_mem_path g q.itemLen q.digestLen hf _ _ _ hl hx, ?_⟩
  have : (unary i).length - 1 = i - 1 := by simp [unary]
  rw [this]
  exact climb_path g _ T _ hl (by omega)

/-- A toy instance: four leaves of one bit, two-bit digests; `extract` finds the collision of a
hash function that ignores its input. -/
example : extract (fun _ => [false, false]) 0 [true] [false]
    [[true, true], [true, true]] [[true, true], [true, true]] =
      some ([true], [false]) := by decide

end MerkleTree

end Foundations
