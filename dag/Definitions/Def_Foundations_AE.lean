import Definitions.Def_Foundations_CPACipher

/-!
# Authenticated encryption and chosen ciphertext security

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 9: a cipher
`E = (E, D)` defined over `(K, M, C)` whose decryption may output `reject`. Three primitives share
its syntax:

* `AECipher p`: correctness, **CPA security** (Definition 5.2, p. 182) and **ciphertext
  integrity** (Attack Game 9.1 and Definition 9.1, pp. 358–359); together these are
  **authenticated encryption** (Definition 9.2, p. 359);
* `CCACipher p`: correctness and **CCA security** (Attack Game 9.2 and Definition 9.5, p. 362);
* `OneCCACipher p`: correctness and **1CCA security** (Definition 9.6, p. 363).

**Spaces.** As for `Foundations.Cipher` (the same `Cipher.Params`): keys uniform in
`K = {0,1}^ℓ` (`keyLen`), messages the words whose length lies in `msgLens`, ciphertexts the
implementation's.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `E` | `k`, `m` | `c` | yes |
| `D` | `k`, `c` | `ok`, `m` | no |

Each receives first the parameters `(1^λ, 1^ℓ, msgLens)`.

**The value `reject`.** The book's `D` outputs a message or a special value `reject`, distinct from
all messages (Section 2.1.1, p. 14). Here `D` has two output variables: a verdict `ok` and a message
`m`. `D` *accepts* with the message `m` when `ok = [true]` (the bit `1`) and `m ∈ M`, and *outputs
`reject`* otherwise (`AcceptsMsg`; an affirmative verdict on a word outside `M` is `reject`, since
the book's `D` returns a message of `M` or `reject`). The book's `D(k, c) ≠ reject` is
`AcceptsMsg p (D(k, c))`. When a decryption is shown to the adversary (Attack Game 9.2), it is sent
as the word `true :: m` for an accepted `m ∈ M` and `[false]` for `reject` (`decAnswerIn`), an
injective encoding of `M ∪ {reject}`.

**Propositions.**

1. `Correct`: for every key `k`, every message `m ∈ M` and every `c` that `E(k, m)` may output,
   `D(k, c)` accepts with the message `m`, that is `Pr[D(k, E(k, m)) = m] = 1` with
   `m ≠ reject`.
2. `CPASecure` with `λ` bits: Attack Game 5.2 for `E` (`CPACipher.CPASecureFor`, the same game
   as the primitive `Foundations.CPACipher`).
3. `CISecure` with `λ` bits (Attack Game 9.1): the challenger draws `k ←R K`; the adversary
   `A : Machine 1` sends messages `m_i ∈ M` and receives `c_i ←R E(k, m_i)`; its output word is
   its candidate ciphertext `c`. `A` wins if `c ∉ {c_1, c_2, …}` and `D(k, c) ≠ reject`.
   For every adversary, `2^λ · CIadv[A, E] ≤ cost A`.
4. `CCASecure` with `λ` bits (Attack Game 9.2): the adversary `A : Machine 2` interleaves
   encryption queries `(m_{i0}, m_{i1})` on channel `0` (answered with `c_i ←R E(k, m_{ib})`) and
   decryption queries `ĉ_j` on channel `1` (answered with the encoding of `D(k, ĉ_j)` above, if
   `ĉ_j` is not among the ciphertexts `c_1, c_2, …` answered so far). For every adversary,
   `2^λ · CCAadv[A, E]² ≤ cost A`.
5. `OneCCASecure` with `λ` bits (Definition 9.6): the same, with a single encryption query.

**Cost.** The worst-case steps of one run each of `E` and `D`, plus the description length of each
machine.

**Parameter conditions.** With `msgLens = ∅` correctness is vacuous and a `D` that rejects
everything is CI secure while CPA security is trivial: the instantiation must take `M ≠ ∅`.

**Modelling choices.**

* `reject` is the explicit verdict output described above.
* Constraints the book places on the adversary are enforced by the challenger: a forbidden
  decryption query (a ciphertext the challenger gave out) and a malformed query are answered with
  the empty word and change nothing; in the 1CCA game, encryption queries after the first answered
  one are answered with the empty word. In the CI game the adversary's candidate `c` is checked at
  the end: a `c` among the given ciphertexts loses.
* In Attack Game 9.2 the book writes the encryption query as `(m_{i0}, m_{i1}) ∈ M²` without
  repeating the requirement "of the same length" of Attack Game 5.2. We require it (the game reuses
  `CPACipher.lorPair`): Theorem 9.1 bounds `CCAadv` by `CPAadv`, which only holds for same-length
  queries, and without it no cipher with variable-length messages is CCA secure (the ciphertext
  length leaks the message length).
* The CI adversary's candidate ciphertext is any word (the ciphertext space is the
  implementation's).
-/

namespace Foundations

open SigabaNeo

namespace AE

open Cipher (Params paramsWord IsMsg)

/-- The algorithms: `E` (`0`) and `D` (`1`). -/
abbrev Alg := Fin 2

/-- `E`, the algorithm `0`. -/
def Alg.enc : Alg := 0

/-- `D`, the algorithm `1`. -/
def Alg.dec : Alg := 1

/-- The signatures of the algorithms. `D` outputs a verdict `ok` (accept iff `ok = [true]`) and a
message `m`. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.enc then
    { name := "E", inputs := ["k", "m"], outputs := ["c"], randomized := true }
  else
    { name := "D", inputs := ["k", "c"], outputs := ["ok", "m"], randomized := false }

/-- An output `(ok, m)` of `D` accepts (is not `reject`): its verdict is the bit `1`. -/
def Accepts (r : List Bool × List Bool) : Prop := r.1 = [true]

instance (r : List Bool × List Bool) : Decidable (Accepts r) :=
  inferInstanceAs (Decidable (r.1 = [true]))

/-- The word showing an output of `D` to the adversary: `true :: m` for an accepted message `m`,
`[false]` for `reject`. -/
def decAnswer (r : List Bool × List Bool) : List Bool :=
  if Accepts r then true :: r.2 else [false]

/-- An output `(ok, m)` of `D` accepts a message of `M`: verdict `1` and `m ∈ M`. The games use
this: an "accepted" output outside the message space is the book's single `reject` (Games 9.1,
9.2 return a message of `M` or `reject`). -/
def AcceptsMsg (p : Params) (r : List Bool × List Bool) : Prop := Accepts r ∧ IsMsg p r.2

instance (p : Params) (r : List Bool × List Bool) : Decidable (AcceptsMsg p r) :=
  inferInstanceAs (Decidable (Accepts r ∧ IsMsg p r.2))

/-- The word showing an output of `D` to the adversary in the games: `true :: m` for an accepted
message `m ∈ M`, `[false]` for everything else (`reject`). -/
def decAnswerIn (p : Params) (r : List Bool × List Bool) : List Bool :=
  if AcceptsMsg p r then true :: r.2 else [false]

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `E(k, m)`: the law of the ciphertext. -/
noncomputable def enc (k m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [k, m]

/-- `D(k, c)`: the law of its output `(ok, m)` (a point mass: `D` is deterministic). -/
noncomputable def dec (k c : List Bool) : PMF (List Bool × List Bool) :=
  out2 impl Alg.dec (paramsWord p) [k, c]

/-- The law of `D(k, E(k, m))`. -/
noncomputable def decryptLaw (k m : List Bool) : PMF (List Bool × List Bool) :=
  (enc p impl k m).bind (dec p impl k)

end Algorithms

/-- Correctness: `D(k, E(k, m))` accepts with the message `m` with probability `1`, for every key
and every message. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ k m : List Bool, k.length = p.keyLen → IsMsg p m → decryptLaw p impl k m ([true], m) = 1

/-- CPA security with `λ` bits (Attack Game 5.2, Definition 5.2) of `E`. -/
def CPASecure (p : Params) (impl : Impl sig) : Prop :=
  CPACipher.CPASecureFor p (enc p impl)

/-! ### Ciphertext integrity (Attack Game 9.1) -/

/-- The challenger of Attack Game 9.1, with the key `k`; its state is the list of the ciphertexts
given out. A message `m ∈ M` is answered with `c ←R E(k, m)`; any other query with the empty
word. -/
noncomputable def ciOracle (p : Params) (impl : Impl sig) (k : List Bool) :
    Fin 1 × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun q cs =>
  if IsMsg p q.2 then (enc p impl k q.2).map fun c => (c, c :: cs) else PMF.pure ([], cs)

/-- Attack Game 9.1: `k ←R K`, the adversary runs against the challenger and outputs `c`; the
result is whether it wins: `c` is new and `D(k, c) ≠ reject`. -/
noncomputable def ciExp (p : Params) (impl : Impl sig) (A : Machine 1) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (A.runWith (ciOracle p impl k) (paramsWord p) []).bind fun r =>
      if r.1 ∈ r.2 then PMF.pure false else (dec p impl k r.1).map fun d => decide (AcceptsMsg p d)

/-- Ciphertext integrity with `λ` bits (Definition 9.1): every adversary has
`cost / CIadv ≥ 2^λ`. -/
def CISecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (ciExp p impl A) fun w => w = true)

/-! ### Chosen ciphertext security (Attack Game 9.2) -/

/-- The challenger of Experiment `b` of Attack Game 9.2, with the key `k`; its state is the list
of the ciphertexts given out. Channel `0` (encryption): a well-formed `(m₀, m₁)` is answered with
`c ←R E(k, m_b)` (in the one-time game, only while no ciphertext was given out). Channel `1`
(decryption): a ciphertext `ĉ` not given out is answered with `D(k, ĉ)` (`decAnswer`). Every other
query is answered with the empty word. -/
noncomputable def ccaOracle (p : Params) (impl : Impl sig) (oneTime b : Bool) (k : List Bool) :
    Fin 2 × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun q cs =>
  if q.1 = 0 then
    if oneTime = true ∧ cs ≠ [] then PMF.pure ([], cs) else
      match CPACipher.lorPair p b q.2 with
      | some m => (enc p impl k m).map fun c => (c, c :: cs)
      | none => PMF.pure ([], cs)
  else
    if q.2 ∈ cs then PMF.pure ([], cs) else (dec p impl k q.2).map fun r => (decAnswerIn p r, cs)

/-- Experiment `b` of Attack Game 9.2 (one-time variant if `oneTime`): `k ←R K`, then the
adversary runs on `(1^λ, 1^ℓ, msgLens)` against the challenger. -/
noncomputable def ccaExp (p : Params) (impl : Impl sig) (oneTime b : Bool) (A : Machine 2) :
    PMF (List Bool × List (List Bool)) :=
  (uniformWord p.keyLen).bind fun k => A.runWith (ccaOracle p impl oneTime b k) (paramsWord p) []

/-- CCA security with `λ` bits (Definition 9.5): every adversary has `cost / CCAadv² ≥ 2^λ`. -/
def CCASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2,
    IndistBits p.secBits A.cost (outputsOne (ccaExp p impl false false A))
      (outputsOne (ccaExp p impl false true A))

/-- 1CCA security with `λ` bits (Definition 9.6): every adversary restricted to a single
encryption query has `cost / 1CCAadv² ≥ 2^λ`. -/
def OneCCASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2,
    IndistBits p.secBits A.cost (outputsOne (ccaExp p impl true false A))
      (outputsOne (ccaExp p impl true true A))

/-- The cost: one run each of `E` and `D` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.enc).time + (impl.machine Alg.dec).time +
    ((impl.machine Alg.enc).descLen + (impl.machine Alg.dec).descLen)

/-! ### Sanity -/

/-- The answers to decryption queries encode `M ∪ {reject}` injectively: `reject` is shown
differently from every accepted message. -/
theorem decAnswer_reject_ne (r r' : List Bool × List Bool) (h : Accepts r) (h' : ¬ Accepts r') :
    decAnswer r ≠ decAnswer r' := by
  simp [decAnswer, h, h']

end AE

/-- An authenticated encryption cipher (Definition 9.2) at the parameters `p`: correctness (`0`),
CPA security (`1`) and ciphertext integrity (`2`). -/
def AECipher (p : Cipher.Params) : Primitive where
  Params := Cipher.Params
  params := p
  encodeParams := Cipher.paramsWord
  Alg := AE.Alg
  sig := AE.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then AE.Correct p impl else if i = 1 then AE.CPASecure p impl else AE.CISecure p impl
  cost _ impl := AE.cost impl

/-- A CCA-secure cipher (Definition 9.5) at the parameters `p`: correctness (`0`) and CCA security
(`1`). -/
def CCACipher (p : Cipher.Params) : Primitive where
  Params := Cipher.Params
  params := p
  encodeParams := Cipher.paramsWord
  Alg := AE.Alg
  sig := AE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then AE.Correct p impl else AE.CCASecure p impl
  cost _ impl := AE.cost impl

/-- A 1CCA-secure cipher (Definition 9.6) at the parameters `p`: correctness (`0`) and 1CCA
security (`1`). -/
def OneCCACipher (p : Cipher.Params) : Primitive where
  Params := Cipher.Params
  params := p
  encodeParams := Cipher.paramsWord
  Alg := AE.Alg
  sig := AE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then AE.Correct p impl else AE.OneCCASecure p impl
  cost _ impl := AE.cost impl

end Foundations
