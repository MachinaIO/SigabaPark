import Definitions.Def_Foundations_Game

/-!
# Nonce-based ciphers secure against chosen plaintext attack

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 5.5, pp. 201–202: a
nonce-based cipher `E = (E, D)` defined over `(K, M, C, N)`, with `c = E(k, m, N)` and
`m = D(k, c, N)`, where the encryption algorithm is **deterministic**; nonce-based CPA security is
Attack Game 5.3 and Definition 5.3 (p. 202).

**Spaces.** Keys uniform in `K = {0,1}^ℓ` (`keyLen`); messages the words whose length lies in
`msgLens`; nonces `N = {0,1}^n` (`nonceLen`); ciphertexts the implementation's.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `E` | `k`, `m`, `N` | `c` | no |
| `D` | `k`, `c`, `N` | `m` | no |

Each receives first the parameters `(1^λ, 1^ℓ, msgLens, 1^n)`.

**Propositions.**

1. `Correct`: `D(k, E(k, m, N), N) = m` for every key `k ∈ {0,1}^ℓ`, message `m ∈ M` and nonce
   `N ∈ {0,1}^n` (p. 202).
2. `NCPASecure` with `λ` bits (Attack Game 5.3): the challenger draws `k ←R K`; the adversary
   `A : Machine 1` sends queries `(m_{i0}, m_{i1}, N_i)` (a word
   `encodeTuple [m_{i0}, m_{i1}, N_i]`, both messages in `M` of the same length, `N_i ∈ N` not
   among the nonces of the previous answered queries), each answered with `c_i ← E(k, m_{ib}, N_i)`;
   malformed queries and queries repeating a nonce are answered with the empty word and change
   nothing. For every adversary, `2^λ · nCPAadv[A, E]² ≤ cost A`.

**Cost.** The worst-case steps of one run each of `E` and `D`, plus the description length of each
machine.

**Parameter conditions.** With `msgLens = ∅` no query is well formed and every cipher is secure;
with `nonceLen = 0` only one query can ever be answered. The instantiation takes `M ≠ ∅` and
nonces long enough for its use.

**Modelling choices.** The book's constraint on the adversary ("a nonce
`N_i ∈ N \ {N_1, …, N_{i−1}}`") is enforced by the challenger, which refuses a repeated nonce; an
adversary that respects the constraint sees the book's game. The nonce space is fixed-length bit
strings (the book leaves `N` abstract).
-/

namespace Foundations

open SigabaNeo

namespace NonceCipher

/-- The parameters of a nonce-based cipher. -/
structure Params where
  /-- `λ`: the bits of security of CPA security. -/
  secBits : ℕ
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- `n`: the nonce space is `{0,1}^n`. -/
  nonceLen : ℕ

/-- The algorithms: `E` (`0`) and `D` (`1`). -/
abbrev Alg := Fin 2

/-- `E`, the algorithm `0`. -/
def Alg.enc : Alg := 0

/-- `D`, the algorithm `1`. -/
def Alg.dec : Alg := 1

/-- The signatures of the algorithms. Both are deterministic (Section 5.5). -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.enc then
    { name := "E", inputs := ["k", "m", "N"], outputs := ["c"], randomized := false }
  else
    { name := "D", inputs := ["k", "c", "N"], outputs := ["m"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, msgLens, 1^n)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens, unary p.nonceLen]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `E(k, m, N)`: the law of the ciphertext (a point mass: `E` is deterministic). -/
noncomputable def enc (k m N : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [k, m, N]

/-- `D(k, c, N)`: the law of its output (a point mass). -/
noncomputable def dec (k c N : List Bool) : PMF (List Bool) :=
  out1 impl Alg.dec (paramsWord p) [k, c, N]

/-- The law of `D(k, E(k, m, N), N)`. -/
noncomputable def decryptLaw (k m N : List Bool) : PMF (List Bool) :=
  (enc p impl k m N).bind fun c => dec p impl k c N

end Algorithms

/-- Correctness: `D(k, E(k, m, N), N) = m` for every key, message and nonce. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ k m N : List Bool, k.length = p.keyLen → IsMsg p m → N.length = p.nonceLen →
    decryptLaw p impl k m N m = 1

/-! ### Nonce-based CPA security (Attack Game 5.3) -/

/-- The challenger of Experiment `b`, with the key `k`; its state is the list of the nonces of the
answered queries. A query `(m₀, m₁, N)` with messages of the same length and a fresh nonce
`N ∈ {0,1}^n` is answered with `E(k, m_b, N)`; any other query with the empty word. -/
noncomputable def ncpaOracle (p : Params) (impl : Impl sig) (b : Bool) (k : List Bool) :
    Fin 1 × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun q used =>
  match decodeArgs 3 q.2 with
  | some [m₀, m₁, N] =>
    if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length ∧ N.length = p.nonceLen ∧ N ∉ used then
      (enc p impl k (if b then m₁ else m₀) N).map fun c => (c, N :: used)
    else PMF.pure ([], used)
  | _ => PMF.pure ([], used)

/-- Experiment `b` of Attack Game 5.3: `k ←R K`, then the adversary runs on the parameters
against the challenger, starting with no used nonce. -/
noncomputable def ncpaExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 1) :
    PMF (List Bool × List (List Bool)) :=
  (uniformWord p.keyLen).bind fun k => A.runWith (ncpaOracle p impl b k) (paramsWord p) []

/-- Nonce-based CPA security with `λ` bits (Definition 5.3): every adversary has
`cost / nCPAadv² ≥ 2^λ`. -/
def NCPASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (ncpaExp p impl false A))
      (outputsOne (ncpaExp p impl true A))

/-- The cost: one run each of `E` and `D` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.enc).time + (impl.machine Alg.dec).time +
    ((impl.machine Alg.enc).descLen + (impl.machine Alg.dec).descLen)

end NonceCipher

/-- A CPA-secure nonce-based cipher at the parameters `p`: correctness (`0`) and nonce-based CPA
security (`1`). -/
def NonceCipher (p : NonceCipher.Params) : Primitive where
  Params := NonceCipher.Params
  params := p
  encodeParams := NonceCipher.paramsWord
  Alg := NonceCipher.Alg
  sig := NonceCipher.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then NonceCipher.Correct p impl else NonceCipher.NCPASecure p impl
  cost _ impl := NonceCipher.cost impl

end Foundations
