import Definitions.Def_Foundations_Game

/-!
# Public-key encryption: semantic, CPA, CCA and 1CCA security, and one-wayness

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6): a public-key encryption scheme
`E = (G, E, D)` defined over `(M, C)` (Definition 11.1, p. 436; Definition 11.3, p. 437–438). Five
primitives share its syntax and its correctness:

* `PKESemSec p`: **semantic security** (Attack Game 11.1, p. 436–437; Definition 11.2, p. 437);
* `PKECPA p`: **CPA security** (Attack Game 11.2 and Definition 11.4, p. 439);
* `PKECCA p`: **CCA security** (Attack Game 12.1, p. 467–468; Definition 12.1, p. 468);
* `PKE1CCA p`: **1CCA security** (Definition 12.2, p. 468);
* `PKEOneWay p`: **one-way encryption** (Attack Game 12.6 and Definition 12.5, p. 495).

**Spaces.** The message space `M` is the set of words whose length lies in `msgLens`. Keys and
ciphertexts are the implementation's words (`C` is not fixed; any word may be submitted as a
ciphertext).

**Reject, explicitly.** `D` outputs "either a message, or a special reject value (distinct from
all messages)" (Definition 11.1). We fix the encoding of this output: `D` outputs `true :: m` to
output the message `m`, and any other word means `reject`; the canonical encoding of `reject` is
`[false]` (`encResult`). `decodeResult` reads `D`'s output as `some m` or `none` (= `reject`), and a
decryption query is answered with the canonical encoding of what `D` output, so a word that `D`
writes beyond "a message or reject" never reaches the adversary.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `G` | | `pk`, `sk` | yes |
| `E` | `pk`, `m` | `c` | yes |
| `D` | `sk`, `c` | `m` or `reject` | no |

Each receives first the parameters `(1^λ, msgLens)`. The system parameter `Λ` of Definition 11.3 is
fixed inside the implementation.

**Propositions.**

1. `Correct` (Definition 11.1; Definition 11.3, item 6): for every `(pk, sk)` that `G` may output,
   every `m ∈ M` and every `c` that `E(pk, m)` may output, `D(sk, c) = m` (`Pr = 1`). Schemes with
   a decryption error are not covered, as in the book.
2. `SemanticallySecure` with `λ` bits (Attack Game 11.1): `(pk, sk) ← G()`; the adversary
   `A : Machine 1` gets `(1^λ, msgLens, pk)` and writes `(m₀, m₁)` (`encodeTuple [m₀, m₁]`, both in
   `M` and of the same length); it is answered `c ← E(pk, m_b)`. Later and malformed queries are
   answered with the empty word. `2^λ · SSadv[A, E]² ≤ cost A`.
3. `CPASecure` with `λ` bits (Attack Game 11.2): the same, but every well-formed query
   `(m_{i0}, m_{i1})` is answered `cᵢ ← E(pk, m_{ib})`. `2^λ · CPAadv[A, E]² ≤ cost A`.
4. `CCASecure` with `λ` bits (Attack Game 12.1): `A : Machine 2` has an encryption channel (`0`),
   answered as in CPA, and a decryption channel (`1`): a query `ĉ` not among the previous answers
   `c₁, c₂, …` of the encryption channel is answered with (the canonical encoding of) `D(sk, ĉ)`;
   a forbidden query is answered with the empty word. `2^λ · CCAadv[A, E]² ≤ cost A`.
5. `OneCCASecure` with `λ` bits (Definition 12.2): as in 4, but only the first well-formed
   encryption query is answered (later ones get the empty word, which restricts the adversary to
   a single encryption query). `2^λ · 1CCAadv[A, E]² ≤ cost A`.
6. `OneWay` with `λ` bits (Attack Game 12.6): `(pk, sk) ← G()`, `x ←R M` uniform, `y ← E(pk, x)`;
   the adversary `A : Machine` gets `(1^λ, msgLens, pk, y)` and outputs `x̂`; it wins if `x̂ = x`.
   `2^λ · OWadv[A, E] ≤ cost A`. The book's explicit randomizer `r ←R R` is the coins of `E`. When
   `msgLens` is empty there is no message and `x` is the empty word.

In the game experiments, the adversary's input carries `pk` (the book's "sends `pk` to the
adversary").

**Parameter conditions.** With `|M| ≤ 1` (`msgLens = ∅` or `msgLens = {0}`) correctness and the
distinguishing notions are trivial and one-wayness is broken by guessing; the instantiation must
take `|M| ≥ 2` (in practice `M` large).

**Cost.** The steps of one run each of `G`, `E` and `D` at their worst case, plus the description
length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace PKE

/-- The parameters of a public-key encryption scheme. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ

/-- The algorithms: `G` (`0`), `E` (`1`) and `D` (`2`). -/
abbrev Alg := Fin 3

/-- `G`, the algorithm `0`. -/
def Alg.keyGen : Alg := 0

/-- `E`, the algorithm `1`. -/
def Alg.enc : Alg := 1

/-- `D`, the algorithm `2`. -/
def Alg.dec : Alg := 2

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.keyGen then
    { name := "G", inputs := [], outputs := ["pk", "sk"], randomized := true }
  else if a = Alg.enc then
    { name := "E", inputs := ["pk", "m"], outputs := ["c"], randomized := true }
  else
    { name := "D", inputs := ["sk", "c"], outputs := ["m"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, encFinset p.msgLens]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

/-- The encoding of the output of `D`: `true :: m` for the message `m`, `[false]` for `reject`. -/
def encResult : Option (List Bool) → List Bool
  | some m => true :: m
  | none => [false]

/-- The output of `D` read as a message (`some m`) or `reject` (`none`): `true :: m` with `m ∈ M`
is the message `m`, every other word is `reject`. -/
def decodeResult (p : Params) : List Bool → Option (List Bool)
  | true :: m => if IsMsg p m then some m else none
  | _ => none

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `G()`: the law of `(pk, sk)`. -/
noncomputable def keyGen : PMF (List Bool × List Bool) :=
  out2 impl Alg.keyGen (paramsWord p) []

/-- `E(pk, m)`: the law of the ciphertext. -/
noncomputable def enc (pk m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [pk, m]

/-- `D(sk, c)`: the law of its output word (a point mass: `D` is deterministic). -/
noncomputable def dec (sk c : List Bool) : PMF (List Bool) :=
  out1 impl Alg.dec (paramsWord p) [sk, c]

end Algorithms

/-- Correctness: for every key pair `G` may output and every message `m`, `D(sk, E(pk, m))`
outputs `m` with probability `1`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ pk sk m : List Bool, (pk, sk) ∈ (keyGen p impl).support → IsMsg p m →
    ((enc p impl pk m).bind (dec p impl sk)) (encResult (some m)) = 1

/-- The adversary's input in the games: `(1^λ, msgLens, pk)`. -/
def view (p : Params) (pk : List Bool) : List Bool :=
  encodeTuple [paramsWord p, pk]

/-! ### Encryption queries (Attack Games 11.1, 11.2 and 12.1) -/

/-- The answer to an encryption query `q` in Experiment `b`: if `q` encodes `(m₀, m₁)`, both
messages of the same length, the law of `E(pk, m_b)`; otherwise `none`. -/
noncomputable def encAnswer (p : Params) (impl : Impl sig) (b : Bool) (pk q : List Bool) :
    Option (PMF (List Bool)) :=
  match decodeArgs 2 q with
  | some [m₀, m₁] =>
    if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length then
      some (enc p impl pk (if b then m₁ else m₀))
    else none
  | _ => none

/-- The challenger of Experiment `b` of Attack Game 11.1: the first well-formed query is answered;
the state records whether it was. -/
noncomputable def ssOracle (p : Params) (impl : Impl sig) (b : Bool) (pk : List Bool) :
    Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun q done =>
  if done then PMF.pure ([], done) else
    match encAnswer p impl b pk q.2 with
    | some μ => μ.map fun c => (c, true)
    | none => PMF.pure ([], done)

/-- The challenger of Experiment `b` of Attack Game 11.2: every well-formed query is answered. -/
noncomputable def cpaOracle (p : Params) (impl : Impl sig) (b : Bool) (pk : List Bool) :
    Fin 1 × List Bool → StateT Unit PMF (List Bool) := fun q s =>
  match encAnswer p impl b pk q.2 with
  | some μ => μ.map fun c => (c, s)
  | none => PMF.pure ([], s)

/-- Experiment `b` of Attack Game 11.1 or 11.2 with the challenger `O`: `(pk, sk) ← G()`, then the
adversary runs on `(1^λ, msgLens, pk)` against `O b pk`. -/
noncomputable def oneChannelExp {σ : Type} (p : Params) (impl : Impl sig)
    (O : Bool → List Bool → Fin 1 × List Bool → StateT σ PMF (List Bool)) (s₀ : σ) (b : Bool)
    (A : Machine 1) : PMF (List Bool × σ) :=
  (keyGen p impl).bind fun keys => A.runWith (O b keys.1) (view p keys.1) s₀

/-- Semantic security with `λ` bits (Definition 11.2): every adversary has
`cost / SSadv² ≥ 2^λ`. -/
def SemanticallySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (oneChannelExp p impl (ssOracle p impl) false false A))
      (outputsOne (oneChannelExp p impl (ssOracle p impl) false true A))

/-- CPA security with `λ` bits (Definition 11.4): every adversary has `cost / CPAadv² ≥ 2^λ`. -/
def CPASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (oneChannelExp p impl (cpaOracle p impl) () false A))
      (outputsOne (oneChannelExp p impl (cpaOracle p impl) () true A))

/-! ### Chosen ciphertext attacks (Attack Game 12.1) -/

/-- The encryption channel of Attack Game 12.1. -/
def encOp : Fin 2 := 0

/-- The decryption channel of Attack Game 12.1. -/
def decOp : Fin 2 := 1

/-- The challenger of Experiment `b` of Attack Game 12.1 with the key pair `(pk, sk)`. The state
is the list of the answers to encryption queries so far. If `single` (Definition 12.2), only the
first well-formed encryption query is answered. A decryption query that is one of the answers to
encryption queries is forbidden and answered with the empty word. -/
noncomputable def ccaOracle (p : Params) (impl : Impl sig) (single : Bool) (b : Bool)
    (pk sk : List Bool) : Fin 2 × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
  fun q cs =>
    if q.1 = encOp then
      if single ∧ cs ≠ [] then PMF.pure ([], cs) else
        match encAnswer p impl b pk q.2 with
        | some μ => μ.map fun c => (c, cs ++ [c])
        | none => PMF.pure ([], cs)
    else
      if q.2 ∈ cs then PMF.pure ([], cs) else
        (dec p impl sk q.2).map fun w => (encResult (decodeResult p w), cs)

/-- Experiment `b` of Attack Game 12.1: `(pk, sk) ← G()`, then the adversary runs on
`(1^λ, msgLens, pk)` against the challenger. -/
noncomputable def ccaExp (p : Params) (impl : Impl sig) (single : Bool) (b : Bool)
    (A : Machine 2) : PMF (List Bool × List (List Bool)) :=
  (keyGen p impl).bind fun keys =>
    A.runWith (ccaOracle p impl single b keys.1 keys.2) (view p keys.1) []

/-- CCA security with `λ` bits (Definition 12.1): every adversary has `cost / CCAadv² ≥ 2^λ`. -/
def CCASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2,
    IndistBits p.secBits A.cost (outputsOne (ccaExp p impl false false A))
      (outputsOne (ccaExp p impl false true A))

/-- 1CCA security with `λ` bits (Definition 12.2): every adversary restricted to one encryption
query has `cost / 1CCAadv² ≥ 2^λ`. -/
def OneCCASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2,
    IndistBits p.secBits A.cost (outputsOne (ccaExp p impl true false A))
      (outputsOne (ccaExp p impl true true A))

/-! ### One-way encryption (Attack Game 12.6) -/

/-- The message space `M` as a finite set. -/
noncomputable def msgSet (p : Params) : Finset (List Bool) :=
  p.msgLens.biUnion fun n => (Finset.univ : Finset (List.Vector Bool n)).image List.Vector.toList

/-- The message space is nonempty when some length is allowed. -/
theorem msgSet_nonempty (p : Params) (h : p.msgLens.Nonempty) : (msgSet p).Nonempty := by
  obtain ⟨n, hn⟩ := h
  exact ⟨(List.Vector.replicate n false).toList,
    Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩⟩

open Classical in
/-- `x ←R M`: the uniform law on the message space (the empty word if there is no message). -/
noncomputable def uniformMsg (p : Params) : PMF (List Bool) :=
  if h : p.msgLens.Nonempty then Cslib.Probability.PMF.uniformOfFinset (msgSet p) (msgSet_nonempty p h)
  else PMF.pure []

/-- Attack Game 12.6: the law of the adversary's output `x̂` with the message `x`. -/
noncomputable def owGame (p : Params) (impl : Impl sig) (A : Machine) :
    PMF (List Bool × List Bool) :=
  (keyGen p impl).bind fun keys =>
    (uniformMsg p).bind fun x =>
      (enc p impl keys.1 x).bind fun y =>
        (A.run (encodeTuple [paramsWord p, keys.1, y])).map fun x' => (x', x)

/-- `OWadv[A, E]`: the probability that `x̂ = x`. -/
noncomputable def owAdv (p : Params) (impl : Impl sig) (A : Machine) : ℝ :=
  prob (owGame p impl A) fun r => r.1 = r.2

/-- One-way encryption with `λ` bits (Definition 12.5): every adversary has
`cost / OWadv ≥ 2^λ`. -/
def OneWay (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (owAdv p impl A)

/-- The cost: one run each of `G`, `E` and `D` at their worst-case steps, plus the description
length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.keyGen).time + (impl.machine Alg.enc).time + (impl.machine Alg.dec).time +
    ((impl.machine Alg.keyGen).descLen + (impl.machine Alg.enc).descLen +
      (impl.machine Alg.dec).descLen)

/-- Sanity: `reject` is distinct from every message. -/
theorem decodeResult_encResult_none (p : Params) : decodeResult p (encResult none) = none := rfl

/-- Sanity: a message decodes as itself. -/
theorem decodeResult_encResult_some (p : Params) (m : List Bool) (h : IsMsg p m) :
    decodeResult p (encResult (some m)) = some m := by
  simp [encResult, decodeResult, h]

end PKE

/-- A semantically secure public-key encryption scheme at the parameters `p`: correctness (`0`)
and semantic security (`1`). -/
def PKESemSec (p : PKE.Params) : Primitive where
  Params := PKE.Params
  params := p
  encodeParams := PKE.paramsWord
  Alg := PKE.Alg
  sig := PKE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PKE.Correct p impl else PKE.SemanticallySecure p impl
  cost _ impl := PKE.cost impl

/-- A CPA-secure public-key encryption scheme at the parameters `p`: correctness (`0`) and CPA
security (`1`). -/
def PKECPA (p : PKE.Params) : Primitive where
  Params := PKE.Params
  params := p
  encodeParams := PKE.paramsWord
  Alg := PKE.Alg
  sig := PKE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PKE.Correct p impl else PKE.CPASecure p impl
  cost _ impl := PKE.cost impl

/-- A CCA-secure public-key encryption scheme at the parameters `p`: correctness (`0`) and CCA
security (`1`). -/
def PKECCA (p : PKE.Params) : Primitive where
  Params := PKE.Params
  params := p
  encodeParams := PKE.paramsWord
  Alg := PKE.Alg
  sig := PKE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PKE.Correct p impl else PKE.CCASecure p impl
  cost _ impl := PKE.cost impl

/-- A 1CCA-secure public-key encryption scheme at the parameters `p`: correctness (`0`) and 1CCA
security (`1`). -/
def PKE1CCA (p : PKE.Params) : Primitive where
  Params := PKE.Params
  params := p
  encodeParams := PKE.paramsWord
  Alg := PKE.Alg
  sig := PKE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PKE.Correct p impl else PKE.OneCCASecure p impl
  cost _ impl := PKE.cost impl

/-- A one-way public-key encryption scheme at the parameters `p`: correctness (`0`) and
one-wayness (`1`). -/
def PKEOneWay (p : PKE.Params) : Primitive where
  Params := PKE.Params
  params := p
  encodeParams := PKE.paramsWord
  Alg := PKE.Alg
  sig := PKE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PKE.Correct p impl else PKE.OneWay p impl
  cost _ impl := PKE.cost impl

end Foundations
