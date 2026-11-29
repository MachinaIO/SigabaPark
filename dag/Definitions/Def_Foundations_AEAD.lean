import Definitions.Def_Foundations_AE

/-!
# Nonce-based authenticated encryption with associated data

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 9.5, pp. 377–379: a
nonce-based AD cipher `E = (E, D)` defined over `(K, M, D, C, N)`, with deterministic
`c = E(k, m, d, N)` and `D(k, c, d, N)`, which outputs a message or `reject`. The primitive
`NonceAEAD p` is a **nonce-based AEAD cipher** (Definition 9.9, p. 379): correctness, **CPA
security** (Definition 9.7, p. 378) and **ciphertext integrity** (Attack Game 9.3 and
Definition 9.8, p. 379).

**Spaces.** Keys uniform in `K = {0,1}^ℓ` (`keyLen`); messages the words whose length lies in
`msgLens`; associated data the words whose length lies in `adLens`; nonces `N = {0,1}^n`
(`nonceLen`); ciphertexts the implementation's.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `E` | `k`, `m`, `d`, `N` | `c` | no |
| `D` | `k`, `c`, `d`, `N` | `ok`, `m` | no |

Each receives first the parameters `(1^λ, 1^ℓ, msgLens, adLens, 1^n)`. As in `Foundations.AE`,
`D` accepts with the message `m` when its verdict `ok` is `[true]` and `m ∈ M`, and outputs
`reject` otherwise (`AE.Accepts` together with `IsMsg`).

**Propositions.**

1. `Correct`: `D(k, E(k, m, d, N), d, N)` accepts with the message `m`, for every key `k`,
   message `m ∈ M`, associated data `d ∈ D` and nonce `N ∈ N` (p. 378).
2. `CPASecure` with `λ` bits (Definition 9.7): the challenger draws `k ←R K`; the adversary
   `A : Machine 1` sends queries `(m_{i0}, m_{i1}, d_i, N_i)` (a word `encodeTuple` of the four,
   messages in `M` of the same length, `d_i ∈ D`, `N_i ∈ N` not among the nonces of the previous
   answered queries), each answered with `c_i ← E(k, m_{ib}, d_i, N_i)`. For every adversary,
   `2^λ · nCPAad adv[A, E]² ≤ cost A`.
3. `CISecure` with `λ` bits (Attack Game 9.3, Definition 9.8): the adversary sends queries
   `(m_i, d_i, N_i)` with a fresh nonce, answered with `c_i ← E(k, m_i, d_i, N_i)`; its output word
   is a candidate triple `encodeTuple [c, d, N]` with `d ∈ D`, `N ∈ N`. It wins if
   `(c, d, N) ∉ {(c_1, d_1, N_1), …}` and `D(k, c, d, N) ≠ reject`. For every adversary,
   `2^λ · nCIad adv[A, E] ≤ cost A`.

**Cost.** The worst-case steps of one run each of `E` and `D`, plus the description length of each
machine.

**Parameter conditions.** With an empty message or associated-data space correctness is vacuous
and a `D` that rejects everything is secure: the instantiation must take both spaces nonempty.

**Modelling choices.** As in `Foundations.AE` and `Foundations.NonceCipher`: `reject` is the
explicit verdict output of `D`; the uniqueness of nonces and the well-formedness of queries are
enforced by the challenger (refused queries are answered with the empty word and change nothing);
a final output that is not a triple `(c, d, N)` with `d ∈ D` and `N ∈ N` loses. The CCA variant
with associated data but without nonces (Definition 9.10, p. 380) has another syntax and is not
formalized here.
-/

namespace Foundations

open SigabaNeo

namespace AEAD

/-- The parameters of a nonce-based AEAD cipher. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- The associated data space: the words whose length is in `adLens`. -/
  adLens : Finset ℕ
  /-- `n`: the nonce space is `{0,1}^n`. -/
  nonceLen : ℕ

/-- The algorithms: `E` (`0`) and `D` (`1`). -/
abbrev Alg := Fin 2

/-- `E`, the algorithm `0`. -/
def Alg.enc : Alg := 0

/-- `D`, the algorithm `1`. -/
def Alg.dec : Alg := 1

/-- The signatures of the algorithms. Both are deterministic; `D` outputs a verdict `ok` (accept
iff `ok = [true]`) and a message `m`. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.enc then
    { name := "E", inputs := ["k", "m", "d", "N"], outputs := ["c"], randomized := false }
  else
    { name := "D", inputs := ["k", "c", "d", "N"], outputs := ["ok", "m"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, msgLens, adLens, 1^n)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens, encFinset p.adLens,
    unary p.nonceLen]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

/-- `d` is associated data: its length is in `adLens`. -/
def IsAD (p : Params) (d : List Bool) : Prop := HasLen p.adLens d

instance (p : Params) (d : List Bool) : Decidable (IsAD p d) :=
  inferInstanceAs (Decidable (HasLen p.adLens d))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `E(k, m, d, N)`: the law of the ciphertext (a point mass: `E` is deterministic). -/
noncomputable def enc (k m d N : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [k, m, d, N]

/-- `D(k, c, d, N)`: the law of its output `(ok, m)` (a point mass). -/
noncomputable def dec (k c d N : List Bool) : PMF (List Bool × List Bool) :=
  out2 impl Alg.dec (paramsWord p) [k, c, d, N]

/-- The law of `D(k, E(k, m, d, N), d, N)`. -/
noncomputable def decryptLaw (k m d N : List Bool) : PMF (List Bool × List Bool) :=
  (enc p impl k m d N).bind fun c => dec p impl k c d N

end Algorithms

/-- Correctness: `D(k, E(k, m, d, N), d, N)` accepts with the message `m`, for every key, message,
associated data and nonce. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ k m d N : List Bool, k.length = p.keyLen → IsMsg p m → IsAD p d → N.length = p.nonceLen →
    decryptLaw p impl k m d N ([true], m) = 1

/-! ### CPA security (Definition 9.7) -/

/-- The challenger of Experiment `b`, with the key `k`; its state is the list of the nonces of the
answered queries. A query `(m₀, m₁, d, N)` with messages of the same length, `d ∈ D` and a fresh
nonce `N ∈ {0,1}^n` is answered with `E(k, m_b, d, N)`; any other query with the empty word. -/
noncomputable def cpaOracle (p : Params) (impl : Impl sig) (b : Bool) (k : List Bool) :
    Fin 1 × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun q used =>
  match decodeArgs 4 q.2 with
  | some [m₀, m₁, d, N] =>
    if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length ∧ IsAD p d ∧ N.length = p.nonceLen ∧
        N ∉ used then
      (enc p impl k (if b then m₁ else m₀) d N).map fun c => (c, N :: used)
    else PMF.pure ([], used)
  | _ => PMF.pure ([], used)

/-- Experiment `b`: `k ←R K`, then the adversary runs on the parameters against the challenger,
starting with no used nonce. -/
noncomputable def cpaExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 1) :
    PMF (List Bool × List (List Bool)) :=
  (uniformWord p.keyLen).bind fun k => A.runWith (cpaOracle p impl b k) (paramsWord p) []

/-- Nonce-based CPA security with associated data, with `λ` bits (Definition 9.7): every
adversary has `cost / nCPAad adv² ≥ 2^λ`. -/
def CPASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (cpaExp p impl false A))
      (outputsOne (cpaExp p impl true A))

/-! ### Ciphertext integrity (Attack Game 9.3, Definition 9.8) -/

/-- The challenger of Attack Game 9.3, with the key `k`; its state is the list of the triples
`(c_i, d_i, N_i)` given out. A query `(m, d, N)` with `m ∈ M`, `d ∈ D` and a nonce `N ∈ {0,1}^n`
not used before is answered with `c ← E(k, m, d, N)`; any other query with the empty word. -/
noncomputable def ciOracle (p : Params) (impl : Impl sig) (k : List Bool) :
    Fin 1 × List Bool →
      StateT (List (List Bool × List Bool × List Bool)) PMF (List Bool) := fun q ts =>
  match decodeArgs 3 q.2 with
  | some [m, d, N] =>
    if IsMsg p m ∧ IsAD p d ∧ N.length = p.nonceLen ∧ N ∉ ts.map (·.2.2) then
      (enc p impl k m d N).map fun c => (c, (c, d, N) :: ts)
    else PMF.pure ([], ts)
  | _ => PMF.pure ([], ts)

/-- Whether the adversary's final output `w` wins against the key `k`, given the triples `ts`
given out: `w` encodes a new triple `(c, d, N)` with `d ∈ D`, `N ∈ N`, and
`D(k, c, d, N) ≠ reject`, i.e. it accepts a message of `M` (an "accepted" output outside `M` is
the single `reject`). -/
noncomputable def ciWin (p : Params) (impl : Impl sig) (k : List Bool)
    (ts : List (List Bool × List Bool × List Bool)) (w : List Bool) : PMF Bool :=
  match decodeArgs 3 w with
  | some [c, d, N] =>
    if IsAD p d ∧ N.length = p.nonceLen ∧ (c, d, N) ∉ ts then
      (dec p impl k c d N).map fun r => decide (AE.Accepts r ∧ IsMsg p r.2)
    else PMF.pure false
  | _ => PMF.pure false

/-- Attack Game 9.3: `k ←R K`, the adversary runs against the challenger and outputs a candidate
triple; the result is whether it wins. -/
noncomputable def ciExp (p : Params) (impl : Impl sig) (A : Machine 1) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (A.runWith (ciOracle p impl k) (paramsWord p) []).bind fun r => ciWin p impl k r.2 r.1

/-- Ciphertext integrity with `λ` bits (Definition 9.8): every adversary has
`cost / nCIad adv ≥ 2^λ`. -/
def CISecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (ciExp p impl A) fun w => w = true)

/-- The cost: one run each of `E` and `D` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.enc).time + (impl.machine Alg.dec).time +
    ((impl.machine Alg.enc).descLen + (impl.machine Alg.dec).descLen)

end AEAD

/-- A nonce-based AEAD cipher (Definition 9.9) at the parameters `p`: correctness (`0`), CPA
security (`1`) and ciphertext integrity (`2`). -/
def NonceAEAD (p : AEAD.Params) : Primitive where
  Params := AEAD.Params
  params := p
  encodeParams := AEAD.paramsWord
  Alg := AEAD.Alg
  sig := AEAD.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then AEAD.Correct p impl else if i = 1 then AEAD.CPASecure p impl
    else AEAD.CISecure p impl
  cost _ impl := AEAD.cost impl

end Foundations
