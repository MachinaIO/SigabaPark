import Definitions.Def_Foundations_ThresholdSig

/-!
# Threshold decryption: AD-only CCA security, CCA security, accurate blaming, consistency

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 22.3: a public-key
threshold decryption scheme `E = (G, E, D, C)` defined over `(M, 𝒟, C)` (Definition 22.11,
p. 944). Three primitives share its syntax and its correctness:

* `ThresholdDec p`: correctness and **AD-only CCA security** (Attack Game 22.5 and
  Definition 22.12, p. 952);
* `ThresholdDecCCA p`: correctness and **CCA security** (Remark 22.10, p. 952–953: Attack
  Game 22.5 with the restriction on decryption queries `(ĉ, d̂) ∉ {(c₁, d₁), (c₂, d₂), …}`);
* `RobustThresholdDec p`: correctness, AD-only CCA security, **accurate blaming**
  (Definition 22.13, p. 953–954) and **consistency** (Attack Game 22.6 and Definition 22.14,
  p. 954); the last two are **robustness** (Definition 22.15, p. 954).

The parameters `(N, t)`, index sets, tuples of shares and blame messages are those of
`Threshold` (`Def_Foundations_ThresholdSig`).

**Spaces.** The message space `M` is the set of words whose length lies in `msgLens`; the space of
associated data `𝒟` the set of words whose length lies in `adLens`. Keys, key shares, ciphertexts
and decryption shares are the implementation's words.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `G` | | `pk`, `pkc`, `sks` | yes |
| `E` | `pk`, `m`, `d` | `c` | yes |
| `D` | `sk_i`, `c`, `d` | `c'_i` | no |
| `C` | `pkc`, `c`, `d`, `J`, `c'_J` | `m`, `reject` or `blame(J*)` | no |

Each receives first the parameters `(1^λ, msgLens, adLens, 1^N, 1^t)`. `sks`, `J` and `c'_J` are
as for threshold signatures. **Output of `C`** on the index set `J`: `false :: encFinset J*` with
`J*` a nonempty subset of `J` is `blame(J*)`; `true :: m` with `m ∈ M` is the plaintext `m`; every
other word is `reject` (canonically `[]`).

**Propositions.**

1. `Correct` (Definition 22.11): for every output of `G(N, t)`, every `m ∈ M`, `d ∈ 𝒟`, every
   `c` that `E(pk, m, d)` may output and every `t`-subset `J`,
   `C(pkc, c, d, J, {D(sk_j, c, d)}_{j∈J}) = m`. (The book's display has the typos `E(pk, c, d)`
   and `C(pkc, c, J, …)`; we read `E(pk, m, d)` and `C(pkc, c, d, J, …)`, as in the syntax.)
2. `ADOnlyCCASecure` with `λ` bits (Attack Game 22.5, static corruption): `A : Machine 3` is run
   on the parameters. On `setupOp` it sends `L`, a `(t − 1)`-subset of `{1, …, N}`, answered with
   `(pk, pkc, {sk_ℓ}_{ℓ∈L})` from `G(N, t)`. On `encOp` it sends encryption queries
   `(m₀, m₁, d)` with `m₀, m₁ ∈ M` of the same length and `d ∈ 𝒟`, answered with
   `E(pk, m_b, d)`. On `decOp` it sends decryption queries `(ĉ, d̂)` with `d̂ ∈ 𝒟` not among the
   associated data of previous encryption queries, answered with all `N` decryption shares
   `D(sk_i, ĉ, d̂)`. `2^λ · thCCA_ado adv[A, E]² ≤ cost A`.
3. `CCASecure` (Remark 22.10): the same, with the restriction that `(ĉ, d̂)` is not among the
   previous pairs `(cᵢ, dᵢ)` of encryption queries and answers.
4. `AccurateBlaming` (Definition 22.13, unconditional): for every output of `G(N, t)`, every
   `(c, d)` (`c` any word, `d ∈ 𝒟`), every `t`-subset `J` and every `t` decryption shares, if
   `C(pkc, c, d, J, {c'_j}) = blame(J*)` then `Pr[D(sk_j, c, d) = c'_j] = 0` for `j ∈ J*`.
5. `Consistent` with `λ` bits (Attack Game 22.6): `A : Machine` gets `(params, pk, pkc, sks)` and
   outputs `(c, d, J₁, {c'_{1j}}, J₂, {c'_{2j}})`; it wins if `d ∈ 𝒟`, `J₁, J₂` are `t`-subsets,
   both outputs of `C` are in `M ∪ {reject}` (no blame) and they differ.
   `2^λ · conPKEadv[A, E] ≤ cost A`.

**Parameters.** As for threshold signatures: `(N, t)` with `0 < t ≤ N` are fixed parameters.

**Modelling choices.** As in `Def_Foundations_ThresholdSig`: the challenger answers queries before
the setup query, later setup queries, malformed and forbidden queries with the empty word and
changes nothing. "Messages of the same length" in encryption queries is required as in the book.

**Parameter conditions.** With `msgLens = ∅` or `adLens = ∅` no encryption query is well formed and
the security notions are trivial. The instantiation must take both spaces nonempty.

**Cost.** The steps of one run each of `G`, `E` and `C` and of `t` runs of `D` (one decryption
share per server of a `t`-subset) at their worst case, plus the description length of each
machine (counted once).
-/

namespace Foundations

open SigabaNeo Threshold

namespace ThresholdDec

/-- The parameters of a threshold decryption scheme. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- The associated data space: the words whose length is in `adLens`. -/
  adLens : Finset ℕ
  /-- `N`: the number of decryption servers. -/
  n : ℕ
  /-- `t`: the number of decryption shares that decrypt. -/
  t : ℕ
  /-- `0 < t`. -/
  t_pos : 0 < t
  /-- `t ≤ N`. -/
  t_le : t ≤ n

/-- The algorithms: `G` (`0`), `E` (`1`), `D` (`2`) and `C` (`3`). -/
abbrev Alg := Fin 4

/-- `G`, the algorithm `0`. -/
def Alg.keyGen : Alg := 0

/-- `E`, the algorithm `1`. -/
def Alg.enc : Alg := 1

/-- `D`, the algorithm `2`. -/
def Alg.dec : Alg := 2

/-- `C`, the algorithm `3`. -/
def Alg.combine : Alg := 3

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.keyGen then
    { name := "G", inputs := [], outputs := ["pk", "pkc", "sks"], randomized := true }
  else if a = Alg.enc then
    { name := "E", inputs := ["pk", "m", "d"], outputs := ["c"], randomized := true }
  else if a = Alg.dec then
    { name := "D", inputs := ["sk_i", "c", "d"], outputs := ["c'_i"], randomized := false }
  else
    { name := "C", inputs := ["pkc", "c", "d", "J", "c'_J"], outputs := ["m"],
      randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, msgLens, adLens, 1^N, 1^t)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, encFinset p.msgLens, encFinset p.adLens, unary p.n, unary p.t]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

/-- `d` is associated data: its length is in `adLens`. -/
def IsAD (p : Params) (d : List Bool) : Prop := HasLen p.adLens d

instance (p : Params) (d : List Bool) : Decidable (IsAD p d) :=
  inferInstanceAs (Decidable (HasLen p.adLens d))

open Classical in
/-- What an output word `w` of `C` on the index set `J` stands for: `none` for `blame(J*)`,
`some (some m)` for the plaintext `m` (`w = true :: m`, `m ∈ M`), `some none` for `reject`. -/
noncomputable def resultOf (p : Params) (J : Finset ℕ) (w : List Bool) :
    Option (Option (List Bool)) :=
  if IsBlame J w then none else
    match w with
    | true :: m => if IsMsg p m then some (some m) else some none
    | _ => some none

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `G(N, t)`: the law of `(pk, pkc, sks)`. -/
noncomputable def keyGen : PMF (List Bool × List Bool × List Bool) :=
  out3 impl Alg.keyGen (paramsWord p) []

/-- `E(pk, m, d)`: the law of the ciphertext. -/
noncomputable def enc (pk m d : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [pk, m, d]

/-- `D(sk_i, c, d)`: the law of the decryption share (a point mass). -/
noncomputable def dec (sk c d : List Bool) : PMF (List Bool) :=
  out1 impl Alg.dec (paramsWord p) [sk, c, d]

/-- `C(pkc, c, d, J, {c'_j}_{j∈J})`: the law of its output word (a point mass). -/
noncomputable def combine (pkc c d : List Bool) (J : Finset ℕ) (shares : List (List Bool)) :
    PMF (List Bool) :=
  out1 impl Alg.combine (paramsWord p) [pkc, c, d, encFinset J, encodeTuple shares]

/-- The law of the decryption shares `D(sk_j, c, d)` for `j ∈ J`, in increasing order of `j`. -/
noncomputable def decAt (sks c d : List Bool) (J : Finset ℕ) : PMF (List (List Bool)) :=
  seqPMF ((sharesAt p.n sks J).map fun sk => dec p impl sk c d)

end Algorithms

/-- Correctness (Definition 22.11): for every output of `G(N, t)`, every message `m`, associated
data `d`, ciphertext `c` that `E(pk, m, d)` may output and `t`-subset `J`, combining the
decryption shares on `J` gives `m`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ keys ∈ (keyGen p impl).support, ∀ (m d : List Bool) (J : Finset ℕ), IsMsg p m → IsAD p d →
    IsIndexSet p.n p.t J → ∀ c ∈ (enc p impl keys.1 m d).support,
      ∀ shares ∈ (decAt p impl keys.2.2 c d J).support,
        ∀ w ∈ (combine p impl keys.2.1 c d J shares).support, resultOf p J w = some (some m)

/-- Accurate blaming (Definition 22.13): for every output of `G(N, t)`, every ciphertext and
associated data, every `t`-subset `J` and every `t` decryption shares, if `C` outputs `blame(J*)`
then no share `c'_j` with `j ∈ J*` is the output of `D(sk_j, c, d)`. -/
def AccurateBlaming (p : Params) (impl : Impl sig) : Prop :=
  ∀ keys ∈ (keyGen p impl).support, ∀ (c d : List Bool) (J : Finset ℕ)
    (shares : List (List Bool)), IsAD p d → IsIndexSet p.n p.t J → shares.length = p.t →
      ∀ w ∈ (combine p impl keys.2.1 c d J shares).support, ∀ Jstar, IsBlameFor J w Jstar →
        ∀ js ∈ (J.sort (· ≤ ·)).zip shares, js.1 ∈ Jstar →
          dec p impl (share p.n keys.2.2 js.1) c d js.2 = 0

/-! ### Attack Game 22.5 and Remark 22.10 -/

/-- The setup channel (the corrupted set `L`). -/
def setupOp : Fin 3 := 0

/-- The encryption query channel. -/
def encOp : Fin 3 := 1

/-- The decryption query channel. -/
def decOp : Fin 3 := 2

/-- The state of the challenger of Attack Game 22.5. -/
structure GameState where
  /-- The output `(pk, pkc, sks)` of `G(N, t)`, once the setup query was answered. -/
  keys : Option (List Bool × List Bool × List Bool) := none
  /-- The pairs `(cᵢ, dᵢ)` of the encryption queries answered so far. -/
  encs : List (List Bool × List Bool) := []

/-- A decryption query `(ĉ, d̂)` is forbidden after the encryption queries `encs`: AD-only
(`full = false`), `d̂` is among their associated data; CCA (`full = true`), `(ĉ, d̂)` is among
the pairs. -/
def Forbidden (full : Bool) (encs : List (List Bool × List Bool)) (c d : List Bool) : Prop :=
  if full then (c, d) ∈ encs else d ∈ encs.map Prod.snd

open Classical in
/-- The challenger of Experiment `b` of Attack Game 22.5 (`full = false`) or of its CCA variant
(Remark 22.10, `full = true`). -/
noncomputable def ccaOracle (p : Params) (impl : Impl sig) (full b : Bool) :
    Fin 3 × List Bool → StateT GameState PMF (List Bool) := fun q s =>
  if q.1 = setupOp then
    match s.keys, decodeSet q.2 with
    | none, some L =>
      if IsIndexSet p.n (p.t - 1) L then
        (keyGen p impl).map fun keys =>
          (encodeTuple [keys.1, keys.2.1, encodeTuple (sharesAt p.n keys.2.2 L)],
            { s with keys := some keys })
      else PMF.pure ([], s)
    | _, _ => PMF.pure ([], s)
  else if q.1 = encOp then
    match s.keys, decodeArgs 3 q.2 with
    | some keys, some [m₀, m₁, d] =>
      if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length ∧ IsAD p d then
        (enc p impl keys.1 (if b then m₁ else m₀) d).map fun c =>
          (c, { s with encs := s.encs ++ [(c, d)] })
      else PMF.pure ([], s)
    | _, _ => PMF.pure ([], s)
  else
    match s.keys, decodeArgs 2 q.2 with
    | some keys, some [c, d] =>
      if IsAD p d ∧ ¬ Forbidden full s.encs c d then
        (decAt p impl keys.2.2 c d (Finset.Icc 1 p.n)).map fun shares => (encodeTuple shares, s)
      else PMF.pure ([], s)
    | _, _ => PMF.pure ([], s)

/-- Experiment `b` of Attack Game 22.5 (or of its CCA variant): the adversary runs on the
parameters against the challenger. -/
noncomputable def ccaExp (p : Params) (impl : Impl sig) (full b : Bool) (A : Machine 3) :
    PMF (List Bool × GameState) :=
  A.runWith (ccaOracle p impl full b) (paramsWord p) {}

/-- AD-only CCA security with `λ` bits (Definition 22.12): every adversary has
`cost / thCCA_ado adv² ≥ 2^λ`. -/
def ADOnlyCCASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 3,
    IndistBits p.secBits A.cost (outputsOne (ccaExp p impl false false A))
      (outputsOne (ccaExp p impl false true A))

/-- CCA security with `λ` bits (Remark 22.10): every adversary has `cost / advantage² ≥ 2^λ`. -/
def CCASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 3,
    IndistBits p.secBits A.cost (outputsOne (ccaExp p impl true false A))
      (outputsOne (ccaExp p impl true true A))

/-! ### Attack Game 22.6 -/

/-- The decoded output of the adversary of Attack Game 22.6:
`(c, d, J₁, {c'_{1j}}, J₂, {c'_{2j}})`. -/
abbrev ConQuery :=
  List Bool × List Bool × Finset ℕ × List (List Bool) × Finset ℕ × List (List Bool)

/-- The outcome of Attack Game 22.6: the decoded output if well formed, and the two output words
of `C`. -/
abbrev ConOutcome := Option ConQuery × List Bool × List Bool

/-- Attack Game 22.6: `G(N, t)`, the adversary gets all its output and outputs
`(c, d, J₁, {c'_{1j}}, J₂, {c'_{2j}})`; the challenger runs `C` on both collections. -/
noncomputable def conExp (p : Params) (impl : Impl sig) (A : Machine) : PMF ConOutcome :=
  (keyGen p impl).bind fun keys =>
    (A.run (encodeTuple [paramsWord p, keys.1, keys.2.1, keys.2.2])).bind fun out =>
      match decodeArgs 6 out with
      | some [c, d, wJ₁, wsh₁, wJ₂, wsh₂] =>
        match decodeSet wJ₁, decodeArgs p.t wsh₁, decodeSet wJ₂, decodeArgs p.t wsh₂ with
        | some J₁, some sh₁, some J₂, some sh₂ =>
          (combine p impl keys.2.1 c d J₁ sh₁).bind fun w₁ =>
            (combine p impl keys.2.1 c d J₂ sh₂).map fun w₂ =>
              (some (c, d, J₁, sh₁, J₂, sh₂), w₁, w₂)
        | _, _, _, _ => PMF.pure (none, [], [])
      | _ => PMF.pure (none, [], [])

/-- The adversary wins Attack Game 22.6: `d ∈ 𝒟`, `J₁` and `J₂` are `t`-subsets, and the two
outputs of `C` are distinct values of `M ∪ {reject}`. -/
def ConWins (p : Params) (o : ConOutcome) : Prop :=
  match o.1 with
  | some (_, d, J₁, _, J₂, _) =>
    IsAD p d ∧ IsIndexSet p.n p.t J₁ ∧ IsIndexSet p.n p.t J₂ ∧
      ∃ r₁ r₂, resultOf p J₁ o.2.1 = some r₁ ∧ resultOf p J₂ o.2.2 = some r₂ ∧ r₁ ≠ r₂
  | none => False

/-- Consistency with `λ` bits (Definition 22.14): every adversary has `cost / conPKEadv ≥ 2^λ`. -/
def Consistent (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (prob (conExp p impl A) (ConWins p))

/-- The cost of one threshold decryption with key generation and encryption: one run each of
`G` and `E`, `t` runs of `D` (one decryption share per server of a `t`-subset), one run of `C`,
at their worst-case steps, plus the description length of each machine (counted once). -/
def cost (p : Params) (impl : Impl sig) : ℕ :=
  (impl.machine Alg.keyGen).time + (impl.machine Alg.enc).time +
    p.t * (impl.machine Alg.dec).time + (impl.machine Alg.combine).time +
    ((impl.machine Alg.keyGen).descLen + (impl.machine Alg.enc).descLen +
      (impl.machine Alg.dec).descLen + (impl.machine Alg.combine).descLen)

/-! ### Sanity lemmas -/

/-- The canonical encoding `true :: m` of a plaintext stands for it. -/
theorem resultOf_true (p : Params) (J : Finset ℕ) (m : List Bool) (h : IsMsg p m) :
    resultOf p J (true :: m) = some (some m) := by
  simp [resultOf, not_isBlame_true, h]

/-- The canonical `reject` word `[]` stands for `reject`. -/
theorem resultOf_nil (p : Params) (J : Finset ℕ) : resultOf p J [] = some none := by
  have : ¬ IsBlame J [] := by
    rintro ⟨_, h, _⟩
    simp at h
  simp [resultOf, this]

/-- CCA forbids fewer decryption queries than AD-only CCA: a query forbidden in the CCA game is
forbidden in the AD-only game. -/
theorem forbidden_full_adOnly (encs : List (List Bool × List Bool)) (c d : List Bool)
    (h : Forbidden true encs c d) : Forbidden false encs c d := by
  simp only [Forbidden, ite_true] at h
  simp only [Forbidden, Bool.false_eq_true, ite_false]
  exact List.mem_map.mpr ⟨(c, d), h, rfl⟩

end ThresholdDec

/-- An AD-only CCA-secure `t`-out-of-`N` threshold decryption scheme at the parameters `p`:
correctness (`0`) and AD-only CCA security (Definition 22.12, `1`). -/
def ThresholdDec (p : ThresholdDec.Params) : Primitive where
  Params := ThresholdDec.Params
  params := p
  encodeParams := ThresholdDec.paramsWord
  Alg := ThresholdDec.Alg
  sig := ThresholdDec.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then ThresholdDec.Correct p impl else ThresholdDec.ADOnlyCCASecure p impl
  cost p impl := ThresholdDec.cost p impl

/-- A CCA-secure `t`-out-of-`N` threshold decryption scheme at the parameters `p`: correctness
(`0`) and CCA security (Remark 22.10, `1`). -/
def ThresholdDecCCA (p : ThresholdDec.Params) : Primitive where
  Params := ThresholdDec.Params
  params := p
  encodeParams := ThresholdDec.paramsWord
  Alg := ThresholdDec.Alg
  sig := ThresholdDec.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then ThresholdDec.Correct p impl else ThresholdDec.CCASecure p impl
  cost p impl := ThresholdDec.cost p impl

/-- An AD-only CCA-secure and robust `t`-out-of-`N` threshold decryption scheme at the parameters
`p`: correctness (`0`), AD-only CCA security (`1`), accurate blaming (Definition 22.13, `2`) and
consistency (Definition 22.14, `3`). -/
def RobustThresholdDec (p : ThresholdDec.Params) : Primitive where
  Params := ThresholdDec.Params
  params := p
  encodeParams := ThresholdDec.paramsWord
  Alg := ThresholdDec.Alg
  sig := ThresholdDec.sig
  PropIndex := Fin 4
  prop i p impl :=
    if i = 0 then ThresholdDec.Correct p impl
    else if i = 1 then ThresholdDec.ADOnlyCCASecure p impl
    else if i = 2 then ThresholdDec.AccurateBlaming p impl
    else ThresholdDec.Consistent p impl
  cost p impl := ThresholdDec.cost p impl

end Foundations
