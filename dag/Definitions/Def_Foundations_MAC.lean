import Definitions.Def_Foundations_Game

/-!
# Message authentication codes

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapters 6 and 7: a MAC system
`I = (S, V)` defined over `(K, M, T)`, and a nonce-based MAC system defined over `(K, M, T, N)`.
Three primitives:

* `MAC p`: correctness (Definition 6.1, p. 217) and **security** (Attack Game 6.1, p. 218, and
  Definition 6.2, p. 219: existential unforgeability under a chosen message attack; mathematical
  details in Definition 6.3, p. 220);
* `MACWithVerification p`: correctness and **security with verification queries**
  (Attack Game 6.2, p. 221; equivalent to Definition 6.2 by Theorem 6.1, with a loss of a factor
  `Q_v`, so it is stated as its own primitive);
* `NonceMAC p`: correctness and **nonce-based MAC security** (Section 7.5, p. 273;
  Attack Game 7.4 and Definition 7.6, p. 274).

**Spaces.** Keys are uniform in `K = {0,1}^ℓ` (`keyLen`), as in the book (`k ←R K`). The message
space `M` is the set of words whose length lies in `msgLens`. The nonce space of a nonce-based MAC
is `N = {0,1}^n` (`nonceLen`). The tag space `T` is the implementation's: every word may be
submitted as a tag, and it is a forgery exactly when `V` accepts it.

**Algorithms** (MAC).

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `S` | `k`, `m` | `t` | yes |
| `V` | `k`, `m`, `t` | `r` | no |

**Algorithms** (nonce-based MAC; both deterministic, as in Section 7.5).

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `S` | `k`, `m`, `N` | `t` | no |
| `V` | `k`, `m`, `t`, `N` | `r` | no |

Each receives first the parameters `(1^λ, 1^ℓ, msgLens)` (with `1^n` appended for a nonce-based
MAC). `V` outputs `accept` as the word `[true]`; every other word is `reject`.

**Propositions.**

1. `Correct`: for every key `k ∈ {0,1}^ℓ` and every `m ∈ M`, `Pr[V(k, m, S(k, m)) = accept] = 1`
   (Definition 6.1, third item).
2. `Secure` with `λ` bits (Attack Game 6.1): the challenger draws `k ←R K`; the adversary
   `A : Machine 1` sends signing queries `m_i ∈ M` (the word `m_i` itself) on its channel and
   receives `t_i ← S(k, m_i)`; malformed queries (not in `M`) are answered with the empty word and
   not recorded. Its output word, read as a pair `encodeTuple [m, t]`, is the candidate forgery.
   `A` wins if `m ∈ M`, `(m, t)` is not among the signed pairs, and `V(k, m, t) = accept`.
   For every adversary, `2^λ · MACadv[A, I] ≤ cost A`.
3. `SecureWithVerification` with `λ` bits (Attack Game 6.2): as above with a second channel for
   verification queries `encodeTuple [m̂, t̂]` with `m̂ ∈ M` and `(m̂, t̂)` not among the
   previously signed pairs, answered with `[V(k, m̂, t̂) = accept]` (`encBit`); forbidden or
   malformed verification queries are answered with the empty word. `A` wins if some verification
   query is answered `accept`; its output is ignored. For every adversary,
   `2^λ · MACvqadv[A, I] ≤ cost A`.
4. `NonceCorrect`: for every key, every `m ∈ M` and every nonce `N ∈ {0,1}^n`,
   `Pr[V(k, m, S(k, m, N), N) = accept] = 1` (Section 7.5).
5. `NonceSecure` with `λ` bits (Attack Game 7.4): signing queries are `encodeTuple [m_i, N_i]` with
   `m_i ∈ M`, `N_i ∈ N` and `N_i` different from every earlier (answered) nonce; others are
   answered with the empty word and not recorded. The output `encodeTuple [m, t, N]` wins if
   `m ∈ M`, `N ∈ N`, `(m, t, N)` is not among the signing triples, and `V(k, m, t, N) = accept`.
   For every adversary, `2^λ · nMACadv[A, I] ≤ cost A`.

**Cost.** The steps of one run each of `S` and `V` at their worst case, plus the description
length of each machine.

**Parameter conditions.** With `msgLens = ∅` correctness is vacuous and no forgery can win (a
forgery must be on a message of `M`): the instantiation must take `M ≠ ∅`.

**Modelling choices.**

* "Efficient adversary, negligible advantage" is `WinBits`: `2^λ · Pr[A wins] ≤ cost A`.
* The tag space is unconstrained (every word); the book's `(m, t) ∈ M × T` restricts only `m`.
* Message lengths are a parameter (`msgLens`); the book's `M` is any finite efficiently
  recognizable set.
* The number of queries is not bounded separately; it is bounded by the adversary's clock, which
  `cost` counts.
* In Attack Game 6.2 the adversary's forbidden verification queries (on a signed pair) are answered
  with the empty word, and the experiment continues; the book only requires that they are not made.
  Likewise, in Attack Game 7.4 a query that reuses a nonce is answered with the empty word.
-/

namespace Foundations

open SigabaNeo

namespace MAC

/-- The parameters of a MAC system. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ

/-- The algorithms: `S` (`0`) and `V` (`1`). -/
abbrev Alg := Fin 2

/-- `S`, the algorithm `0`. -/
def Alg.sign : Alg := 0

/-- `V`, the algorithm `1`. -/
def Alg.verify : Alg := 1

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.sign then
    { name := "S", inputs := ["k", "m"], outputs := ["t"], randomized := true }
  else
    { name := "V", inputs := ["k", "m", "t"], outputs := ["r"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

/-- The output word `r` of `V` is `accept`: it is `[true]`. -/
def Accepts (r : List Bool) : Bool := decide (r = [true])

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `S(k, m)`: the law of the tag. -/
noncomputable def sign (k m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.sign (paramsWord p) [k, m]

/-- `V(k, m, t)`: the law of its output (a point mass: `V` is deterministic). -/
noncomputable def verify (k m t : List Bool) : PMF (List Bool) :=
  out1 impl Alg.verify (paramsWord p) [k, m, t]

/-- The law of the decision `V(k, m, t) = accept`. -/
noncomputable def accepts (k m t : List Bool) : PMF Bool :=
  (verify p impl k m t).map Accepts

/-- The law of the decision `V(k, m, S(k, m)) = accept`. -/
noncomputable def honestLaw (k m : List Bool) : PMF Bool :=
  (sign p impl k m).bind (accepts p impl k m)

end Algorithms

/-- Correctness (Definition 6.1): tags generated by `S` are accepted by `V` with probability `1`,
for every key and every message. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ k m : List Bool, k.length = p.keyLen → IsMsg p m → honestLaw p impl k m true = 1

/-! ### Security (Attack Game 6.1) -/

/-- The signing oracle with the key `k`: a query `m ∈ M` is answered with `t ← S(k, m)` and the
pair `(m, t)` is recorded; other queries are answered with the empty word. The state is the list
of signed pairs. -/
noncomputable def signOracle (p : Params) (impl : Impl sig) (k : List Bool) :
    Fin 1 × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) := fun q signed =>
  if IsMsg p q.2 then (sign p impl k q.2).map fun t => (t, signed ++ [(q.2, t)])
  else PMF.pure ([], signed)

/-- Whether the candidate forgery `w` (a word `encodeTuple [m, t]`) wins against the key `k`,
given the signed pairs: `m ∈ M`, `(m, t)` is new and `V(k, m, t) = accept`. -/
noncomputable def forgeryWins (p : Params) (impl : Impl sig) (k : List Bool)
    (signed : List (List Bool × List Bool)) (w : List Bool) : PMF Bool :=
  match decodeArgs 2 w with
  | some [m, t] => if IsMsg p m ∧ (m, t) ∉ signed then accepts p impl k m t else PMF.pure false
  | _ => PMF.pure false

/-- Attack Game 6.1: `k ←R K`, the adversary runs on `(1^λ, 1^ℓ, msgLens)` against the signing
oracle, and its output is checked as a forgery. The law of the event "`A` wins". -/
noncomputable def forgeExp (p : Params) (impl : Impl sig) (A : Machine 1) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (A.runWith (signOracle p impl k) (paramsWord p) []).bind fun r =>
      forgeryWins p impl k r.2 r.1

/-- Security with `λ` bits (Definition 6.2): every adversary has `cost / MACadv ≥ 2^λ`. -/
def Secure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (forgeExp p impl A) fun b => b = true)

/-! ### Security with verification queries (Attack Game 6.2) -/

/-- The signing channel. -/
def signOp : Fin 2 := 0

/-- The verification channel. -/
def verifyOp : Fin 2 := 1

/-- The challenger of Attack Game 6.2 with the key `k`. The state is the list of signed pairs and
whether some verification query was answered `accept`. -/
noncomputable def vqOracle (p : Params) (impl : Impl sig) (k : List Bool) :
    Fin 2 × List Bool → StateT (List (List Bool × List Bool) × Bool) PMF (List Bool) :=
  fun q s =>
    if q.1 = signOp then
      if IsMsg p q.2 then (sign p impl k q.2).map fun t => (t, (s.1 ++ [(q.2, t)], s.2))
      else PMF.pure ([], s)
    else
      match decodeArgs 2 q.2 with
      | some [m, t] =>
        if IsMsg p m ∧ (m, t) ∉ s.1 then
          (accepts p impl k m t).map fun acc => (encBit acc, (s.1, s.2 || acc))
        else PMF.pure ([], s)
      | _ => PMF.pure ([], s)

/-- Attack Game 6.2: `k ←R K`, the adversary runs against the challenger; the law of the event
"some verification query was answered `accept`". -/
noncomputable def vqExp (p : Params) (impl : Impl sig) (A : Machine 2) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (A.runWith (vqOracle p impl k) (paramsWord p) ([], false)).map fun r => r.2.2

/-- Security with verification queries with `λ` bits: every adversary has
`cost / MACvqadv ≥ 2^λ`. -/
def SecureWithVerification (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2, WinBits p.secBits A.cost (prob (vqExp p impl A) fun b => b = true)

/-- The cost: one run each of `S` and `V` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.sign).time + (impl.machine Alg.verify).time +
    ((impl.machine Alg.sign).descLen + (impl.machine Alg.verify).descLen)

end MAC

namespace NonceMAC

/-- The parameters of a nonce-based MAC system. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- `n`: the nonce space is `{0,1}^n`. -/
  nonceLen : ℕ

/-- The algorithms: `S` (`0`) and `V` (`1`). -/
abbrev Alg := Fin 2

/-- `S`, the algorithm `0`. -/
def Alg.sign : Alg := 0

/-- `V`, the algorithm `1`. -/
def Alg.verify : Alg := 1

/-- The signatures of the algorithms (both deterministic, Section 7.5). -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.sign then
    { name := "S", inputs := ["k", "m", "N"], outputs := ["t"], randomized := false }
  else
    { name := "V", inputs := ["k", "m", "t", "N"], outputs := ["r"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, msgLens, 1^n)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens, unary p.nonceLen]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

/-- `N` is a nonce: it has `n` bits. -/
def IsNonce (p : Params) (N : List Bool) : Prop := N.length = p.nonceLen

instance (p : Params) (N : List Bool) : Decidable (IsNonce p N) :=
  inferInstanceAs (Decidable (N.length = p.nonceLen))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `S(k, m, N)`: the law of the tag (a point mass). -/
noncomputable def sign (k m N : List Bool) : PMF (List Bool) :=
  out1 impl Alg.sign (paramsWord p) [k, m, N]

/-- `V(k, m, t, N)`: the law of its output (a point mass). -/
noncomputable def verify (k m t N : List Bool) : PMF (List Bool) :=
  out1 impl Alg.verify (paramsWord p) [k, m, t, N]

/-- The law of the decision `V(k, m, t, N) = accept`. -/
noncomputable def accepts (k m t N : List Bool) : PMF Bool :=
  (verify p impl k m t N).map MAC.Accepts

/-- The law of the decision `V(k, m, S(k, m, N), N) = accept`. -/
noncomputable def honestLaw (k m N : List Bool) : PMF Bool :=
  (sign p impl k m N).bind fun t => accepts p impl k m t N

end Algorithms

/-- Correctness (Section 7.5): `V(k, m, S(k, m, N), N) = accept` for every key, message and
nonce. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ k m N : List Bool, k.length = p.keyLen → IsMsg p m → IsNonce p N →
    honestLaw p impl k m N true = 1

/-- A signing triple `(m, t, N)`. -/
abbrev Triple := List Bool × List Bool × List Bool

/-- The signing oracle of Attack Game 7.4 with the key `k`: a query `encodeTuple [m, N]` with
`m ∈ M`, `N ∈ N` and a nonce not used before is answered with `t ← S(k, m, N)` and `(m, t, N)` is
recorded; other queries are answered with the empty word. -/
noncomputable def signOracle (p : Params) (impl : Impl sig) (k : List Bool) :
    Fin 1 × List Bool → StateT (List Triple) PMF (List Bool) := fun q signed =>
  match decodeArgs 2 q.2 with
  | some [m, N] =>
    if IsMsg p m ∧ IsNonce p N ∧ N ∉ signed.map (fun x => x.2.2) then
      (sign p impl k m N).map fun t => (t, signed ++ [(m, t, N)])
    else PMF.pure ([], signed)
  | _ => PMF.pure ([], signed)

/-- Whether the candidate forgery `w` (a word `encodeTuple [m, t, N]`) wins against the key `k`:
`m ∈ M`, `N ∈ N`, `(m, t, N)` is new and `V(k, m, t, N) = accept`. -/
noncomputable def forgeryWins (p : Params) (impl : Impl sig) (k : List Bool)
    (signed : List Triple) (w : List Bool) : PMF Bool :=
  match decodeArgs 3 w with
  | some [m, t, N] =>
    if IsMsg p m ∧ IsNonce p N ∧ (m, t, N) ∉ signed then accepts p impl k m t N
    else PMF.pure false
  | _ => PMF.pure false

/-- Attack Game 7.4: the law of the event "`A` wins". -/
noncomputable def forgeExp (p : Params) (impl : Impl sig) (A : Machine 1) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (A.runWith (signOracle p impl k) (paramsWord p) []).bind fun r =>
      forgeryWins p impl k r.2 r.1

/-- Nonce-based MAC security with `λ` bits (Definition 7.6): every adversary has
`cost / nMACadv ≥ 2^λ`. -/
def Secure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (forgeExp p impl A) fun b => b = true)

/-- The cost: one run each of `S` and `V` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.sign).time + (impl.machine Alg.verify).time +
    ((impl.machine Alg.sign).descLen + (impl.machine Alg.verify).descLen)

end NonceMAC

/-- A secure MAC system (Definition 6.2) at the parameters `p`: correctness (`0`) and security
against chosen message attacks (`1`, Attack Game 6.1). -/
def MAC (p : MAC.Params) : Primitive where
  Params := MAC.Params
  params := p
  encodeParams := MAC.paramsWord
  Alg := MAC.Alg
  sig := MAC.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then MAC.Correct p impl else MAC.Secure p impl
  cost _ impl := MAC.cost impl

/-- A MAC system secure in the presence of verification queries at the parameters `p`:
correctness (`0`) and security in Attack Game 6.2 (`1`). -/
def MACWithVerification (p : MAC.Params) : Primitive where
  Params := MAC.Params
  params := p
  encodeParams := MAC.paramsWord
  Alg := MAC.Alg
  sig := MAC.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then MAC.Correct p impl else MAC.SecureWithVerification p impl
  cost _ impl := MAC.cost impl

/-- A secure nonce-based MAC system (Definition 7.6) at the parameters `p`: correctness (`0`) and
security in Attack Game 7.4 (`1`). -/
def NonceMAC (p : NonceMAC.Params) : Primitive where
  Params := NonceMAC.Params
  params := p
  encodeParams := NonceMAC.paramsWord
  Alg := NonceMAC.Alg
  sig := NonceMAC.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then NonceMAC.Correct p impl else NonceMAC.Secure p impl
  cost _ impl := NonceMAC.cost impl

end Foundations
