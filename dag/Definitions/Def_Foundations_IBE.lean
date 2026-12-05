import Definitions.Def_Foundations_Game

/-!
# Identity based encryption: semantic security, private IBE, selective security

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 15.6: an identity based
encryption scheme `Eid = (S, G, E, D)` defined over `(ID, M, C)` (Definition 15.8, p. 644).
Three primitives share its syntax and its correctness:

* `IBE p`: **semantic security** (adaptive security; Attack Game 15.5, p. 645, and
  Definition 15.9, p. 646);
* `PrivateIBE p`: **semantically secure and private** (anonymous) IBE (Attack Game 15.6 and
  Definition 15.10, p. 646);
* `SelectiveIBE p`: **selective security** (Attack Game 15.7 and Definition 15.11, p. 647).

**Spaces.** The identity space `ID` is the set of words whose length lies in `idLens`, and the
message space `M` the set of words whose length lies in `msgLens`. Keys and ciphertexts are the
implementation's.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `S` | | `mpk`, `msk` | yes |
| `G` | `msk`, `id` | `sk_id` | yes |
| `E` | `mpk`, `id`, `m` | `c` | yes |
| `D` | `sk_id`, `c` | `m` | no |

Each receives first the parameters `(1^λ, idLens, msgLens)`. `D` outputs a word; an output that
is not the message is a failure of correctness (the book's `reject` is any such word).

**Propositions.**

1. `Correct` (Definition 15.8): for every `(mpk, msk)` that `S` may output, every `id ∈ ID` and
   every `m ∈ M`, `Pr[D(G(msk, id), E(mpk, id, m)) = m] = 1`.
2. `SemanticallySecure` with `λ` bits (Attack Game 15.5): in Experiment `b`, `(mpk, msk) ← S()`;
   the adversary `A : Machine 2` gets `(params, mpk)` as input. On channel `keyOp` it sends key
   queries `id'ⱼ ∈ ID`, answered with `G(msk, id'ⱼ)`; on channel `encOp` it sends one encryption
   query `(id, m₀, m₁)` with `m₀, m₁ ∈ M` of the same length, answered with `E(mpk, id, m_b)`.
   No key query may be for `id`. Every adversary has `2^λ · SSadv[A, Eid]² ≤ cost A`.
3. `PrivatelySecure` (Attack Game 15.6): the same, except that the encryption query is
   `((id₀, m₀), (id₁, m₁))`, answered with `E(mpk, id_b, m_b)`, and no key query may be for `id₀`
   or `id₁`; `2^λ · PrSSadv[A, Eid]² ≤ cost A`.
4. `SelectivelySecure` (Attack Game 15.7): the adversary `A : Machine 3` is run on the
   parameters; on channel `selectOp` it first sends the challenge identity `id ∈ ID`, and the
   challenger answers `mpk` from `(mpk, msk) ← S()`; then key queries (not for `id`) on `keyOp`
   and one encryption query `(m₀, m₁)` on `encOp`, answered with `E(mpk, id, m_b)`;
   `2^λ · SelSSadv[A, Eid]² ≤ cost A`.

**Parameter conditions.** With `idLens = ∅` or `msgLens = ∅` no encryption query is well formed,
so the two experiments coincide and every implementation (with a then vacuous `Correct`) is
secure. The instantiation must take both spaces nonempty.

**Cost.** The steps of one run each of `S`, `G`, `E` and `D` at their worst case, plus the
description length of each machine.

**Modelling choices.**

* The book restricts the adversary ("we require that the adversary never issue a key query for the
  identity used in its encryption query"; "at most one encryption query"). Here the challenger
  enforces the restriction: a key query for a challenge identity (after the encryption query), an
  encryption query for an identity already key-queried, and a second encryption query are
  answered with the empty word and change nothing. So are malformed queries (identities not in
  `ID`, messages not in `M`, messages of different lengths, words that encode no tuple). An
  adversary that violates the restriction thus behaves as one that does not and simulates the
  empty answers, so the class of adversaries is the book's.
* The master public key is handed to the adversary as part of its input word
  `encodeTuple [params, mpk]` in Attack Games 15.5 and 15.6. In Attack Game 15.7 it is the answer
  to the selection query, so that the identity is chosen before `mpk` is seen; queries before the
  selection are answered with the empty word.
* A single encryption query, as in the book (Remark 15.12 notes that more do not help).
-/

namespace Foundations

open SigabaNeo

namespace IBE

/-- The parameters of an IBE scheme. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- The identity space: the words whose length is in `idLens`. -/
  idLens : Finset ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ

/-- The algorithms: `S` (`0`), `G` (`1`), `E` (`2`) and `D` (`3`). -/
abbrev Alg := Fin 4

/-- `S`, the algorithm `0`. -/
def Alg.setup : Alg := 0

/-- `G`, the algorithm `1`. -/
def Alg.keyGen : Alg := 1

/-- `E`, the algorithm `2`. -/
def Alg.enc : Alg := 2

/-- `D`, the algorithm `3`. -/
def Alg.dec : Alg := 3

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.setup then
    { name := "S", inputs := [], outputs := ["mpk", "msk"], randomized := true }
  else if a = Alg.keyGen then
    { name := "G", inputs := ["msk", "id"], outputs := ["sk_id"], randomized := true }
  else if a = Alg.enc then
    { name := "E", inputs := ["mpk", "id", "m"], outputs := ["c"], randomized := true }
  else
    { name := "D", inputs := ["sk_id", "c"], outputs := ["m"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, idLens, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, encFinset p.idLens, encFinset p.msgLens]

/-- `id` is an identity: its length is in `idLens`. -/
def IsId (p : Params) (id : List Bool) : Prop := HasLen p.idLens id

instance (p : Params) (id : List Bool) : Decidable (IsId p id) :=
  inferInstanceAs (Decidable (HasLen p.idLens id))

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `S()`: the law of `(mpk, msk)`. -/
noncomputable def setup : PMF (List Bool × List Bool) :=
  out2 impl Alg.setup (paramsWord p) []

/-- `G(msk, id)`: the law of `sk_id`. -/
noncomputable def keyGen (msk id : List Bool) : PMF (List Bool) :=
  out1 impl Alg.keyGen (paramsWord p) [msk, id]

/-- `E(mpk, id, m)`: the law of the ciphertext. -/
noncomputable def enc (mpk id m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [mpk, id, m]

/-- `D(sk_id, c)`: the law of its output (a point mass: `D` is deterministic). -/
noncomputable def dec (sk c : List Bool) : PMF (List Bool) :=
  out1 impl Alg.dec (paramsWord p) [sk, c]

/-- The law of `D(G(msk, id), E(mpk, id, m))`. -/
noncomputable def decryptLaw (mpk msk id m : List Bool) : PMF (List Bool) :=
  (keyGen p impl msk id).bind fun sk => (enc p impl mpk id m).bind (dec p impl sk)

end Algorithms

/-- Correctness (Definition 15.8): for every master key pair `S` may output, every identity and
every message, decryption with a key for the identity undoes encryption with probability `1`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ keys ∈ (setup p impl).support, ∀ id m : List Bool, IsId p id → IsMsg p m →
    decryptLaw p impl keys.1 keys.2 id m m = 1

/-! ### Attack Games 15.5 and 15.6 -/

/-- The key query channel. -/
def keyOp : Fin 2 := 0

/-- The encryption query channel. -/
def encOp : Fin 2 := 1

/-- The state of the challenger of Attack Games 15.5 and 15.6. -/
structure GameState where
  /-- The identities of the key queries answered so far. -/
  keyed : List (List Bool) := []
  /-- The identities of the encryption query (`id₀`, `id₁`), once answered. -/
  targets : List (List Bool) := []
  /-- Whether the encryption query was answered. -/
  challenged : Bool := false

/-- The encryption query of Attack Game 15.5, `(id, m₀, m₁)`, read as `(id, m₀, id, m₁)`. -/
noncomputable def parseSS (w : List Bool) :
    Option (List Bool × List Bool × List Bool × List Bool) :=
  match decodeArgs 3 w with
  | some [id, m₀, m₁] => some (id, m₀, id, m₁)
  | _ => none

/-- The encryption query of Attack Game 15.6, `((id₀, m₀), (id₁, m₁))`, encoded as the tuple
`(id₀, m₀, id₁, m₁)`. -/
noncomputable def parsePrivate (w : List Bool) :
    Option (List Bool × List Bool × List Bool × List Bool) :=
  match decodeArgs 4 w with
  | some [id₀, m₀, id₁, m₁] => some (id₀, m₀, id₁, m₁)
  | _ => none

/-- The challenger of Experiment `b` with the master keys `(mpk, msk)`, whose encryption queries
are read by `parse` as `(id₀, m₀, id₁, m₁)`. A key query for an identity in `ID` that is not a
challenge identity is answered with `G(msk, id)`; the first well-formed encryption query whose
identities were not key-queried is answered with `E(mpk, id_b, m_b)`. -/
noncomputable def ssOracle (p : Params) (impl : Impl sig)
    (parse : List Bool → Option (List Bool × List Bool × List Bool × List Bool))
    (b : Bool) (mpk msk : List Bool) :
    Fin 2 × List Bool → StateT GameState PMF (List Bool) := fun q s =>
  if q.1 = keyOp then
    if IsId p q.2 ∧ q.2 ∉ s.targets then
      (keyGen p impl msk q.2).map fun sk => (sk, { s with keyed := s.keyed ++ [q.2] })
    else PMF.pure ([], s)
  else
    match parse q.2 with
    | some (id₀, m₀, id₁, m₁) =>
      if s.challenged = false ∧ IsId p id₀ ∧ IsId p id₁ ∧ IsMsg p m₀ ∧ IsMsg p m₁ ∧
          m₀.length = m₁.length ∧ id₀ ∉ s.keyed ∧ id₁ ∉ s.keyed then
        (enc p impl mpk (if b then id₁ else id₀) (if b then m₁ else m₀)).map fun c =>
          (c, { s with targets := [id₀, id₁], challenged := true })
      else PMF.pure ([], s)
    | none => PMF.pure ([], s)

/-- Experiment `b` of Attack Game 15.5 (`parse = parseSS`) or 15.6 (`parse = parsePrivate`):
`(mpk, msk) ← S()`, then the adversary runs on `(params, mpk)` against the challenger. -/
noncomputable def ssExp (p : Params) (impl : Impl sig)
    (parse : List Bool → Option (List Bool × List Bool × List Bool × List Bool))
    (b : Bool) (A : Machine 2) : PMF (List Bool × GameState) :=
  (setup p impl).bind fun keys =>
    A.runWith (ssOracle p impl parse b keys.1 keys.2) (encodeTuple [paramsWord p, keys.1]) {}

/-- Semantic security with `λ` bits (Definition 15.9): every adversary has
`cost / SSadv² ≥ 2^λ`. -/
def SemanticallySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2,
    IndistBits p.secBits A.cost (outputsOne (ssExp p impl parseSS false A))
      (outputsOne (ssExp p impl parseSS true A))

/-- Semantic security and privacy with `λ` bits (Definition 15.10): every adversary has
`cost / PrSSadv² ≥ 2^λ`. -/
def PrivatelySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2,
    IndistBits p.secBits A.cost (outputsOne (ssExp p impl parsePrivate false A))
      (outputsOne (ssExp p impl parsePrivate true A))

/-! ### Attack Game 15.7 -/

/-- The channel on which the adversary selects the challenge identity (answered with `mpk`). -/
def selSelectOp : Fin 3 := 0

/-- The key query channel. -/
def selKeyOp : Fin 3 := 1

/-- The encryption query channel. -/
def selEncOp : Fin 3 := 2

/-- The state of the challenger of Attack Game 15.7. -/
structure SelState where
  /-- The challenge identity, once selected. -/
  target : Option (List Bool) := none
  /-- The master public key. -/
  mpk : List Bool := []
  /-- The master secret key. -/
  msk : List Bool := []
  /-- Whether the encryption query was answered. -/
  challenged : Bool := false

/-- The challenger of Experiment `b` of Attack Game 15.7. The first selection query `id ∈ ID`
runs `(mpk, msk) ← S()` and is answered with `mpk`; afterwards, key queries for identities in
`ID` other than `id` are answered with `G(msk, ·)`, and the first encryption query `(m₀, m₁)` of
equal-length messages with `E(mpk, id, m_b)`. -/
noncomputable def selOracle (p : Params) (impl : Impl sig) (b : Bool) :
    Fin 3 × List Bool → StateT SelState PMF (List Bool) := fun q s =>
  if q.1 = selSelectOp then
    match s.target with
    | none =>
      if IsId p q.2 then
        (setup p impl).map fun keys =>
          (keys.1, { s with target := some q.2, mpk := keys.1, msk := keys.2 })
      else PMF.pure ([], s)
    | some _ => PMF.pure ([], s)
  else if q.1 = selKeyOp then
    match s.target with
    | some id =>
      if IsId p q.2 ∧ q.2 ≠ id then (keyGen p impl s.msk q.2).map fun sk => (sk, s)
      else PMF.pure ([], s)
    | none => PMF.pure ([], s)
  else
    match s.target, decodeArgs 2 q.2 with
    | some id, some [m₀, m₁] =>
      if s.challenged = false ∧ IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length then
        (enc p impl s.mpk id (if b then m₁ else m₀)).map fun c => (c, { s with challenged := true })
      else PMF.pure ([], s)
    | _, _ => PMF.pure ([], s)

/-- Experiment `b` of Attack Game 15.7: the adversary runs on the parameters against the
challenger. -/
noncomputable def selExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 3) :
    PMF (List Bool × SelState) :=
  A.runWith (selOracle p impl b) (paramsWord p) {}

/-- Selective security with `λ` bits (Definition 15.11): every adversary has
`cost / SelSSadv² ≥ 2^λ`. -/
def SelectivelySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 3,
    IndistBits p.secBits A.cost (outputsOne (selExp p impl false A))
      (outputsOne (selExp p impl true A))

/-- The cost: one run each of `S`, `G`, `E` and `D` at their worst-case steps, plus the
description length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.setup).time + (impl.machine Alg.keyGen).time +
    (impl.machine Alg.enc).time + (impl.machine Alg.dec).time +
    ((impl.machine Alg.setup).descLen + (impl.machine Alg.keyGen).descLen +
      (impl.machine Alg.enc).descLen + (impl.machine Alg.dec).descLen)

/-! ### Sanity lemmas -/

/-- An encryption query of Attack Game 15.5 is one of Attack Game 15.6 with `id₀ = id₁`: the
two parsers agree on `(id, m₀, id, m₁)`. -/
theorem parseSS_eq_parsePrivate (id m₀ m₁ : List Bool) :
    parseSS (encodeTuple [id, m₀, m₁]) = parsePrivate (encodeTuple [id, m₀, id, m₁]) := by
  have h3 : decodeArgs 3 (encodeTuple [id, m₀, m₁]) = some [id, m₀, m₁] := by
    have h : ∃ xs : List (List Bool), xs.length = 3 ∧ encodeTuple xs = encodeTuple [id, m₀, m₁] :=
      ⟨_, rfl, rfl⟩
    unfold decodeArgs
    rw [dite_eq_left h]
    exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)
  have h4 : decodeArgs 4 (encodeTuple [id, m₀, id, m₁]) = some [id, m₀, id, m₁] := by
    have h : ∃ xs : List (List Bool), xs.length = 4 ∧
        encodeTuple xs = encodeTuple [id, m₀, id, m₁] := ⟨_, rfl, rfl⟩
    unfold decodeArgs
    rw [dite_eq_left h]
    exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)
  unfold parseSS parsePrivate
  rw [h3, h4]

end IBE

/-- A semantically secure IBE scheme at the parameters `p`: correctness (`0`) and semantic
security (Definition 15.9, `1`). -/
def IBE (p : IBE.Params) : Primitive where
  Params := IBE.Params
  params := p
  encodeParams := IBE.paramsWord
  Alg := IBE.Alg
  sig := IBE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then IBE.Correct p impl else IBE.SemanticallySecure p impl
  cost _ impl := IBE.cost impl

/-- A semantically secure and private IBE scheme at the parameters `p`: correctness (`0`) and
semantic security with privacy (Definition 15.10, `1`). -/
def PrivateIBE (p : IBE.Params) : Primitive where
  Params := IBE.Params
  params := p
  encodeParams := IBE.paramsWord
  Alg := IBE.Alg
  sig := IBE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then IBE.Correct p impl else IBE.PrivatelySecure p impl
  cost _ impl := IBE.cost impl

/-- A selectively secure IBE scheme at the parameters `p`: correctness (`0`) and selective
security (Definition 15.11, `1`). -/
def SelectiveIBE (p : IBE.Params) : Primitive where
  Params := IBE.Params
  params := p
  encodeParams := IBE.paramsWord
  Alg := IBE.Alg
  sig := IBE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then IBE.Correct p impl else IBE.SelectivelySecure p impl
  cost _ impl := IBE.cost impl

end Foundations
