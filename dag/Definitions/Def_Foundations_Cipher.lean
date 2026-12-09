import Definitions.Def_Foundations_Game

/-!
# Ciphers: perfect security and semantic security

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 2: a cipher
`E = (E, D)` defined over `(K, M, C)`. Two primitives share its syntax:

* `ShannonCipher p`: correctness and **perfect security** (Definition 2.1, p. 8;
  formulation (iii) of Theorem 2.1);
* `Cipher p`: correctness and **semantic security** (Attack Game 2.1 and Definition 2.2,
  p. 16; computational ciphers, Definition 2.10, p. 30).

**Spaces.** The key space is `K = {0,1}^ℓ` (`keyLen`), and the key is uniform, as in the book
(`k ←R K`). The message space `M` is the set of words whose length lies in `msgLens` (a single
length for fixed-length ciphers such as the one-time pad of Example 2.1, a range for the
variable-length one-time pad of Example 2.3). The ciphertext space is the implementation's.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `E` | `k`, `m` | `c` | yes |
| `D` | `k`, `c` | `m` | no |

Each receives first the parameters `(1^λ, 1^ℓ, msgLens)`. `E` may be probabilistic (Definition
2.10, item 4; a Shannon cipher is the special case of a deterministic `E`). `D` outputs a word;
an output that is not the message is a failure of correctness (the book's `reject` is any such
word).

**Propositions.**

1. `Correct`: for every key `k ∈ {0,1}^ℓ`, every `m ∈ M` and every `c` that `E(k, m)` may
   output, `D(k, c) = m` (Definition 2.10, item 6; the correctness property of Section 2.1.1),
   that is `Pr[D(k, E(k, m)) = m] = 1`.
2. `PerfectlySecure` (Shannon cipher): for `k ←R K`, the random variables `E(k, m)` have the
   same law for all `m ∈ M` (Theorem 2.1 (iii), equivalent to Definition 2.1; for a probabilistic
   `E` this is the statement of Definition 2.1 with its coins included).
3. `SemanticallySecure` with `λ` bits (Attack Game 2.1): the adversary `A : Machine 1` sends
   `(m₀, m₁)` (a word `encodeTuple [m₀, m₁]`, both in `M` and of the same length) on its only
   channel; the challenger draws `k ←R K` and answers `c ← E(k, m_b)`; later queries are answered
   with the empty word, and so are malformed ones. For every adversary,
   `2^λ · SSadv[A, E]² ≤ cost A`, where `SSadv[A, E] = |Pr[W₀] − Pr[W₁]|` and `W_b` is the
   event that `A` outputs `1` in Experiment `b`.

**Cost.** The steps of one run each of `E` and `D` at their worst case (the machine's clock), plus
the description length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace Cipher

/-- The parameters of a cipher. -/
structure Params where
  /-- `λ`: the bits of security of semantic security. -/
  secBits : ℕ
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ

/-- The algorithms: `E` (`0`) and `D` (`1`). -/
abbrev Alg := Fin 2

/-- `E`, the algorithm `0`. -/
def Alg.enc : Alg := 0

/-- `D`, the algorithm `1`. -/
def Alg.dec : Alg := 1

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.enc then
    { name := "E", inputs := ["k", "m"], outputs := ["c"], randomized := true }
  else
    { name := "D", inputs := ["k", "c"], outputs := ["m"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `E(k, m)`: the law of the ciphertext. -/
noncomputable def enc (k m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [k, m]

/-- `D(k, c)`: the law of its output (a point mass: `D` is deterministic). -/
noncomputable def dec (k c : List Bool) : PMF (List Bool) :=
  out1 impl Alg.dec (paramsWord p) [k, c]

/-- The law of `D(k, E(k, m))`. -/
noncomputable def decryptLaw (k m : List Bool) : PMF (List Bool) :=
  (enc p impl k m).bind (dec p impl k)

/-- The law of `E(k, m)` for `k ←R K`. -/
noncomputable def cipherLaw (m : List Bool) : PMF (List Bool) :=
  (uniformWord p.keyLen).bind fun k => enc p impl k m

end Algorithms

/-- Correctness: `D(k, E(k, m)) = m` with probability `1` for every key and every message. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ k m : List Bool, k.length = p.keyLen → IsMsg p m → decryptLaw p impl k m m = 1

/-- Perfect security (Definition 2.1, in the form (iii) of Theorem 2.1): for a uniform key, the
ciphertext has the same law for every message. -/
def PerfectlySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ m₀ m₁ : List Bool, IsMsg p m₀ → IsMsg p m₁ → cipherLaw p impl m₀ = cipherLaw p impl m₁

/-! ### Semantic security (Attack Game 2.1) -/

/-- The challenger of Experiment `b`, with the key `k`: the first well-formed query
`(m₀, m₁)` is answered with `E(k, m_b)`; the state records whether it was answered. -/
noncomputable def ssOracle (p : Params) (impl : Impl sig) (b : Bool) (k : List Bool) :
    Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun q done =>
  if done then PMF.pure ([], done) else
    match decodeArgs 2 q.2 with
    | some [m₀, m₁] =>
      if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length then
        (enc p impl k (if b then m₁ else m₀)).map fun c => (c, true)
      else PMF.pure ([], done)
    | _ => PMF.pure ([], done)

/-- Experiment `b` of Attack Game 2.1: `k ←R K`, then the adversary runs on `(1^λ, 1^ℓ, msgLens)`
against the challenger. -/
noncomputable def ssExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 1) :
    PMF (List Bool × Bool) :=
  (uniformWord p.keyLen).bind fun k => A.runWith (ssOracle p impl b k) (paramsWord p) false

/-- Semantic security with `λ` bits (Definition 2.2): every adversary has
`cost / SSadv² ≥ 2^λ`. -/
def SemanticallySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (ssExp p impl false A))
      (outputsOne (ssExp p impl true A))

/-- The cost: one run each of `E` and `D` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.enc).time + (impl.machine Alg.dec).time +
    ((impl.machine Alg.enc).descLen + (impl.machine Alg.dec).descLen)

end Cipher

/-- A Shannon cipher at the parameters `p`: correctness (`0`) and perfect security (`1`). -/
def ShannonCipher (p : Cipher.Params) : Primitive where
  Params := Cipher.Params
  params := p
  encodeParams := Cipher.paramsWord
  Alg := Cipher.Alg
  sig := Cipher.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then Cipher.Correct p impl else Cipher.PerfectlySecure p impl
  cost _ impl := Cipher.cost impl

/-- A semantically secure cipher at the parameters `p`: correctness (`0`) and semantic security
(`1`). -/
def Cipher (p : Cipher.Params) : Primitive where
  Params := Cipher.Params
  params := p
  encodeParams := Cipher.paramsWord
  Alg := Cipher.Alg
  sig := Cipher.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then Cipher.Correct p impl else Cipher.SemanticallySecure p impl
  cost _ impl := Cipher.cost impl

end Foundations
