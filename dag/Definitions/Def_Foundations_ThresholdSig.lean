import Definitions.Def_Foundations_Game

/-!
# Threshold signatures: security, accurate blaming, consistency

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 22.2: a threshold
signature scheme `(G, S, V, C)` defined over `(M, Σ)` (Definition 22.3, p. 930). Two primitives
share its syntax and its correctness:

* `ThresholdSig p`: correctness and **security** (Attack Game 22.1 and Definition 22.4, p. 935);
* `RobustThresholdSig p`: correctness, security, **accurate blaming** (Definition 22.5, p. 936)
  and **consistency** (Attack Game 22.2 and Definition 22.6, p. 936–937); the last two are
  **robustness** (Definition 22.7, p. 937).

The namespace `Threshold` holds the vocabulary shared with threshold decryption
(`Def_Foundations_ThresholdDec`): the parameters `(N, t)`, index sets, tuples of shares and the
encoding of `blame(J*)`.

**Spaces.** The message space `M` is the set of words whose length lies in `msgLens`. Keys, key
shares, signature shares and signatures (`Σ`) are the implementation's words.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `G` | | `pk`, `pkc`, `sks` | yes |
| `S` | `sk_i`, `m` | `σ'_i` | yes |
| `V` | `pk`, `m`, `σ` | `accept` | no |
| `C` | `pkc`, `m`, `J`, `σ'_J` | `σ` or `blame(J*)` | no |

Each receives first the parameters `(1^λ, msgLens, 1^N, 1^t)`; so `G` is the book's `G(N, t)`.
`G` outputs the `N` key shares as one variable `sks = encodeTuple [sk₁, …, sk_N]`, and `sk_i` is
the `i`-th component of `decodeTuple N sks` (the empty word for every `i` if `sks` is no
`N`-tuple). `C` receives `J ⊆ {1, …, N}` as `encFinset J` and the shares `σ'_j`, `j ∈ J`, in
increasing order of `j`, as a tuple. `V` accepts by outputting `[true]`.

**Output of `C`.** The word `false :: encFinset J*` with `J*` a nonempty subset of `J` is
`blame(J*)`; every other word `w` is the signature `w.tail` (canonically `true :: σ` for `σ`). So
every output is a signature or a blame message, as Definition 22.3 asks, and a malformed blame
message counts as a (probably invalid) signature.

**Propositions.**

1. `Correct` (Definition 22.3): for every output of `G(N, t)`, every `m ∈ M` and every `t`-subset
   `J` of `{1, …, N}`, `V(pk, m, C(pkc, m, J, {S(sk_j, m)}_{j∈J})) = accept` with probability `1`
   (in particular `C` outputs a signature).
2. `Secure` with `λ` bits (Attack Game 22.1, static corruption): the adversary `A : Machine 2`
   is run on the parameters. On channel `setupOp` it sends `L ⊆ {1, …, N}` with `|L| = t − 1`;
   the challenger runs `G(N, t)` and answers `(pk, pkc, {sk_ℓ}_{ℓ∈L})`. Then on channel `signOp`
   it sends signing queries `m_j ∈ M`, answered with all `N` signature shares
   `σ'_{j,i} ← S(sk_i, m_j)`. Its output encodes a forgery `(m, σ)`; it wins if `m ∈ M`,
   `V(pk, m, σ) = accept` and `m ∉ {m₁, m₂, …}`. `2^λ · thSIGadv[A, S] ≤ cost A`.
3. `AccurateBlaming` (Definition 22.5, unconditional): for every output of `G(N, t)`, every
   `m ∈ M`, every `t`-subset `J` and every collection of `t` shares `{σ'_j}_{j∈J}`, if
   `C(pkc, m, J, {σ'_j}) = blame(J*)` then `Pr[S(sk_j, m) = σ'_j] = 0` for every `j ∈ J*`.
4. `Consistent` with `λ` bits (Attack Game 22.2): `A : Machine` gets `(params, pk, pkc, sks)`
   (all of `G`'s output) and outputs `(m, J, {σ'_j}_{j∈J})`; it wins if `m ∈ M`, `J` is a
   `t`-subset, there are `t` shares, `C` outputs a signature `σ` and `V(pk, m, σ) = reject`.
   `2^λ · conSIGadv[A, S] ≤ cost A`.

**Parameters.** As for secret sharing (`Def_Foundations_SecretSharing`), the "allowable" `(N, t)`
the adversary chooses in Attack Games 22.1 and 22.2 are the fixed parameters of the primitive
(one primitive per allowable pair), with `0 < t ≤ N`.

**Modelling choices.**

* The challenger enforces the order of Attack Game 22.1: signing queries before the setup query,
  setup queries after the first, and malformed queries (a set that is not a `(t − 1)`-subset of
  `{1, …, N}`, a word that is no message) are answered with the empty word and change nothing.
  An adversary that does not send a setup query has no public key and loses.
* The book's `J*` must be nonempty and inside `J`; such a blame is the only kind `C` can output
  (see above).
* In `AccurateBlaming` the collection `{σ'_j}_{j∈J}` is any `t` words; `m` ranges over `M`.

**Parameter conditions.** With `msgLens = ∅` the notions are vacuous. The instantiation must take
`M` nonempty.

**Cost.** The steps of one run each of `G`, `V` and `C` and of `t` runs of `S` (a use of the
scheme runs `S` once per server of a `t`-subset for each signature) at their worst case, plus the
description length of each machine (counted once).
-/

namespace Foundations

open SigabaNeo

/-! ### Vocabulary shared by threshold signatures and threshold decryption -/

namespace Threshold

/-- The first three output variables of a run of algorithm `a`. -/
noncomputable def out3 {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig) (a : Alg)
    (pw : List Bool) (xs : List (List Bool)) : PMF (List Bool × List Bool × List Bool) :=
  (impl.run a pw xs).map fun out => (out.getD 0 [], out.getD 1 [], out.getD 2 [])

/-- Independent samples from each law of a list, in order. -/
noncomputable def seqPMF (μs : List (PMF (List Bool))) : PMF (List (List Bool)) :=
  μs.foldr (fun μ acc => μ.bind fun x => acc.map fun xs => x :: xs) (PMF.pure [])

/-- `J` is a subset of `{1, …, N}` of size `k`. -/
def IsIndexSet (n k : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ Finset.Icc 1 n ∧ J.card = k

open Classical in
/-- The finite set of numbers a word encodes (`encFinset`), if any. -/
noncomputable def decodeSet (w : List Bool) : Option (Finset ℕ) :=
  if h : ∃ J : Finset ℕ, encFinset J = w then some (Classical.choose h) else none

/-- The `i`-th key share (`i ≥ 1`) of the tuple `sks` of `N` key shares (the empty word if `sks` is
no `N`-tuple). -/
noncomputable def share (n : ℕ) (sks : List Bool) (i : ℕ) : List Bool :=
  (decodeTuple n sks).getD (i - 1) []

/-- The key shares `sk_ℓ` for `ℓ ∈ L`, in increasing order of `ℓ`. -/
noncomputable def sharesAt (n : ℕ) (sks : List Bool) (L : Finset ℕ) : List (List Bool) :=
  (L.sort (· ≤ ·)).map (share n sks)

/-- The word `w`, an output of a combiner on the index set `J`, is `blame(J*)`:
`w = false :: encFinset J*` with `J*` a nonempty subset of `J`. -/
def IsBlameFor (J : Finset ℕ) (w : List Bool) (Jstar : Finset ℕ) : Prop :=
  w = false :: encFinset Jstar ∧ Jstar.Nonempty ∧ Jstar ⊆ J

/-- The word `w` is a blame message for some `J*`. -/
def IsBlame (J : Finset ℕ) (w : List Bool) : Prop := ∃ Jstar, IsBlameFor J w Jstar

/-- A `k`-subset of `{1, …, N}` exists when `k ≤ N`. -/
theorem exists_indexSet {n k : ℕ} (h : k ≤ n) : ∃ J, IsIndexSet n k J :=
  ⟨Finset.Icc 1 k, fun j hj => by
      simp only [Finset.mem_Icc] at hj ⊢
      exact ⟨hj.1, hj.2.trans h⟩,
    by simp⟩

/-- A word that starts with `true` is never a blame message. -/
theorem not_isBlame_true (J : Finset ℕ) (w : List Bool) : ¬ IsBlame J (true :: w) := by
  rintro ⟨_, h, _⟩
  simp at h

end Threshold

namespace ThresholdSig

open Threshold

/-- The parameters of a threshold signature scheme. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- `N`: the number of signing servers. -/
  n : ℕ
  /-- `t`: the number of signature shares that make a signature. -/
  t : ℕ
  /-- `0 < t`. -/
  t_pos : 0 < t
  /-- `t ≤ N`. -/
  t_le : t ≤ n

/-- The algorithms: `G` (`0`), `S` (`1`), `V` (`2`) and `C` (`3`). -/
abbrev Alg := Fin 4

/-- `G`, the algorithm `0`. -/
def Alg.keyGen : Alg := 0

/-- `S`, the algorithm `1`. -/
def Alg.sign : Alg := 1

/-- `V`, the algorithm `2`. -/
def Alg.verify : Alg := 2

/-- `C`, the algorithm `3`. -/
def Alg.combine : Alg := 3

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.keyGen then
    { name := "G", inputs := [], outputs := ["pk", "pkc", "sks"], randomized := true }
  else if a = Alg.sign then
    { name := "S", inputs := ["sk_i", "m"], outputs := ["σ'_i"], randomized := true }
  else if a = Alg.verify then
    { name := "V", inputs := ["pk", "m", "σ"], outputs := ["accept"], randomized := false }
  else
    { name := "C", inputs := ["pkc", "m", "J", "σ'_J"], outputs := ["σ"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, msgLens, 1^N, 1^t)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, encFinset p.msgLens, unary p.n, unary p.t]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

open Classical in
/-- The signature an output word `w` of `C` on the index set `J` stands for: `none` for
`blame(J*)`, otherwise `w.tail`. -/
noncomputable def sigOf (J : Finset ℕ) (w : List Bool) : Option (List Bool) :=
  if IsBlame J w then none else some w.tail

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `G(N, t)`: the law of `(pk, pkc, sks)`. -/
noncomputable def keyGen : PMF (List Bool × List Bool × List Bool) :=
  out3 impl Alg.keyGen (paramsWord p) []

/-- `S(sk_i, m)`: the law of the signature share. -/
noncomputable def sign (sk m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.sign (paramsWord p) [sk, m]

/-- `V(pk, m, σ)`: the law of its output word (a point mass); `[true]` is `accept`. -/
noncomputable def verify (pk m σ : List Bool) : PMF (List Bool) :=
  out1 impl Alg.verify (paramsWord p) [pk, m, σ]

/-- `C(pkc, m, J, {σ'_j}_{j∈J})`: the law of its output word (a point mass). -/
noncomputable def combine (pkc m : List Bool) (J : Finset ℕ) (shares : List (List Bool)) :
    PMF (List Bool) :=
  out1 impl Alg.combine (paramsWord p) [pkc, m, encFinset J, encodeTuple shares]

/-- The law of the signature shares `S(sk_j, m)` for `j ∈ J`, in increasing order of `j`. -/
noncomputable def signAt (sks m : List Bool) (J : Finset ℕ) : PMF (List (List Bool)) :=
  seqPMF ((sharesAt p.n sks J).map fun sk => sign p impl sk m)

end Algorithms

/-- `V` accepts `σ` on `m`: every output of `V(pk, m, σ)` is `[true]`. -/
def Accepts (p : Params) (impl : Impl sig) (pk m σ : List Bool) : Prop :=
  ∀ v ∈ (verify p impl pk m σ).support, v = [true]

/-- Correctness (Definition 22.3): for every output of `G(N, t)`, every message and every
`t`-subset `J`, combining the honest shares on `J` gives a signature that `V` accepts, with
probability `1`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ keys ∈ (keyGen p impl).support, ∀ (m : List Bool) (J : Finset ℕ), IsMsg p m →
    IsIndexSet p.n p.t J →
      ∀ shares ∈ (signAt p impl keys.2.2 m J).support,
        ∀ w ∈ (combine p impl keys.2.1 m J shares).support,
          ∃ σ, sigOf J w = some σ ∧ Accepts p impl keys.1 m σ

/-- Accurate blaming (Definition 22.5): for every output of `G(N, t)`, every message, every
`t`-subset `J` and every `t` signature shares, if `C` outputs `blame(J*)` then no share `σ'_j`
with `j ∈ J*` is a possible output of `S(sk_j, m)`. -/
def AccurateBlaming (p : Params) (impl : Impl sig) : Prop :=
  ∀ keys ∈ (keyGen p impl).support, ∀ (m : List Bool) (J : Finset ℕ)
    (shares : List (List Bool)), IsMsg p m → IsIndexSet p.n p.t J → shares.length = p.t →
      ∀ w ∈ (combine p impl keys.2.1 m J shares).support, ∀ Jstar, IsBlameFor J w Jstar →
        ∀ js ∈ (J.sort (· ≤ ·)).zip shares, js.1 ∈ Jstar →
          sign p impl (share p.n keys.2.2 js.1) m js.2 = 0

/-! ### Attack Game 22.1 -/

/-- The setup channel (the corrupted set `L`). -/
def setupOp : Fin 2 := 0

/-- The signing query channel. -/
def signOp : Fin 2 := 1

/-- The state of the challenger of Attack Game 22.1. -/
structure GameState where
  /-- The output `(pk, pkc, sks)` of `G(N, t)`, once the setup query was answered. -/
  keys : Option (List Bool × List Bool × List Bool) := none
  /-- The signing queries answered so far. -/
  queried : List (List Bool) := []

open Classical in
/-- The challenger of Attack Game 22.1. The first setup query `L`, a `(t − 1)`-subset of
`{1, …, N}`, runs `G(N, t)` and is answered with `(pk, pkc, {sk_ℓ}_{ℓ∈L})`; afterwards a signing
query `m ∈ M` is answered with the `N` shares `S(sk_i, m)`. -/
noncomputable def thOracle (p : Params) (impl : Impl sig) :
    Fin 2 × List Bool → StateT GameState PMF (List Bool) := fun q s =>
  if q.1 = setupOp then
    match s.keys, decodeSet q.2 with
    | none, some L =>
      if IsIndexSet p.n (p.t - 1) L then
        (keyGen p impl).map fun keys =>
          (encodeTuple [keys.1, keys.2.1, encodeTuple (sharesAt p.n keys.2.2 L)],
            { s with keys := some keys })
      else PMF.pure ([], s)
    | _, _ => PMF.pure ([], s)
  else
    match s.keys with
    | some keys =>
      if IsMsg p q.2 then
        (signAt p impl keys.2.2 q.2 (Finset.Icc 1 p.n)).map fun shares =>
          (encodeTuple shares, { s with queried := s.queried ++ [q.2] })
      else PMF.pure ([], s)
    | none => PMF.pure ([], s)

/-- The outcome of Attack Game 22.1: the forgery `(m, σ)` if the output encodes a pair and the
setup was done, the signing queries, and the output word of `V(pk, m, σ)`. -/
abbrev Outcome := Option (List Bool × List Bool) × List (List Bool) × List Bool

/-- Attack Game 22.1: the adversary runs on the parameters against the challenger, and its
forgery `(m, σ)` is verified with `V(pk, m, σ)`. -/
noncomputable def forgeExp (p : Params) (impl : Impl sig) (A : Machine 2) : PMF Outcome :=
  (A.runWith (thOracle p impl) (paramsWord p) {}).bind fun r =>
    match r.2.keys, decodeArgs 2 r.1 with
    | some keys, some [m, σ] =>
      (verify p impl keys.1 m σ).map fun v => (some (m, σ), r.2.queried, v)
    | _, _ => PMF.pure (none, r.2.queried, [])

/-- The adversary wins Attack Game 22.1: `m ∈ M`, `V(pk, m, σ) = accept`, `m` is new. -/
def Wins (p : Params) (o : Outcome) : Prop :=
  match o.1 with
  | some (m, _) => IsMsg p m ∧ o.2.2 = [true] ∧ m ∉ o.2.1
  | none => False

/-- Security with `λ` bits (Definition 22.4): every adversary has `cost / thSIGadv ≥ 2^λ`. -/
def Secure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2, WinBits p.secBits A.cost (prob (forgeExp p impl A) (Wins p))

/-! ### Attack Game 22.2 -/

/-- The outcome of Attack Game 22.2: the decoded output `(m, J, {σ'_j})` if well formed, the
output word of `C`, and the output word of `V` on the signature it stands for. -/
abbrev ConOutcome := Option (List Bool × Finset ℕ × List (List Bool)) × List Bool × List Bool

/-- Attack Game 22.2: `G(N, t)`, the adversary gets all its output and outputs
`(m, J, {σ'_j}_{j∈J})`; the challenger runs `C` and verifies the signature it stands for. -/
noncomputable def conExp (p : Params) (impl : Impl sig) (A : Machine) : PMF ConOutcome :=
  (keyGen p impl).bind fun keys =>
    (A.run (encodeTuple [paramsWord p, keys.1, keys.2.1, keys.2.2])).bind fun out =>
      match decodeArgs 3 out with
      | some [m, wJ, wsh] =>
        match decodeSet wJ, decodeArgs p.t wsh with
        | some J, some shares =>
          (combine p impl keys.2.1 m J shares).bind fun w =>
            (verify p impl keys.1 m w.tail).map fun v => (some (m, J, shares), w, v)
        | _, _ => PMF.pure (none, [], [])
      | _ => PMF.pure (none, [], [])

/-- The adversary wins Attack Game 22.2: `m ∈ M`, `J` is a `t`-subset, `C` outputs a signature
(no blame) and `V` rejects it. -/
def ConWins (p : Params) (o : ConOutcome) : Prop :=
  match o.1 with
  | some (m, J, _) => IsMsg p m ∧ IsIndexSet p.n p.t J ∧ ¬ IsBlame J o.2.1 ∧ o.2.2 ≠ [true]
  | none => False

/-- Consistency with `λ` bits (Definition 22.6): every adversary has `cost / conSIGadv ≥ 2^λ`. -/
def Consistent (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (prob (conExp p impl A) (ConWins p))

/-- The cost of one threshold signing operation with key generation: one run of `G`, `t` runs of
`S` (one signature share per server of a `t`-subset), one run each of `V` and `C`, at their
worst-case steps, plus the description length of each machine (counted once). -/
def cost (p : Params) (impl : Impl sig) : ℕ :=
  (impl.machine Alg.keyGen).time + p.t * (impl.machine Alg.sign).time +
    (impl.machine Alg.verify).time + (impl.machine Alg.combine).time +
    ((impl.machine Alg.keyGen).descLen + (impl.machine Alg.sign).descLen +
      (impl.machine Alg.verify).descLen + (impl.machine Alg.combine).descLen)

/-! ### Sanity lemmas -/

/-- The canonical encoding `true :: σ` of a signature stands for `σ`. -/
theorem sigOf_true (J : Finset ℕ) (σ : List Bool) : sigOf J (true :: σ) = some σ := by
  simp [sigOf, not_isBlame_true]

/-- A `t`-subset and a `(t − 1)`-subset of `{1, …, N}` exist, so neither the games nor
correctness are vacuous for want of index sets. -/
theorem exists_indexSets (p : Params) :
    (∃ J, IsIndexSet p.n p.t J) ∧ ∃ L, IsIndexSet p.n (p.t - 1) L :=
  ⟨exists_indexSet p.t_le, exists_indexSet (by have := p.t_le; omega)⟩

end ThresholdSig

/-- A secure `t`-out-of-`N` threshold signature scheme at the parameters `p`: correctness (`0`)
and security (Definition 22.4, `1`). -/
def ThresholdSig (p : ThresholdSig.Params) : Primitive where
  Params := ThresholdSig.Params
  params := p
  encodeParams := ThresholdSig.paramsWord
  Alg := ThresholdSig.Alg
  sig := ThresholdSig.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then ThresholdSig.Correct p impl else ThresholdSig.Secure p impl
  cost p impl := ThresholdSig.cost p impl

/-- A secure and robust `t`-out-of-`N` threshold signature scheme at the parameters `p`:
correctness (`0`), security (`1`), accurate blaming (Definition 22.5, `2`) and consistency
(Definition 22.6, `3`). -/
def RobustThresholdSig (p : ThresholdSig.Params) : Primitive where
  Params := ThresholdSig.Params
  params := p
  encodeParams := ThresholdSig.paramsWord
  Alg := ThresholdSig.Alg
  sig := ThresholdSig.sig
  PropIndex := Fin 4
  prop i p impl :=
    if i = 0 then ThresholdSig.Correct p impl
    else if i = 1 then ThresholdSig.Secure p impl
    else if i = 2 then ThresholdSig.AccurateBlaming p impl
    else ThresholdSig.Consistent p impl
  cost p impl := ThresholdSig.cost p impl

end Foundations
