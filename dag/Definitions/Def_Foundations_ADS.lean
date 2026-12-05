import Definitions.Def_Foundations_Game

/-!
# Authenticated data structures for set membership

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 8.9.1: an authenticated
data structure scheme `D = (H, P, V)` defined over `(Xⁿ, Y)` (Definition 8.3, p. 323) and its
security (Attack Game 8.2 and Definition 8.4, p. 324). The Merkle tree is the example
(Theorem 8.8).

**System parameter.** Security is a search game: the adversary outputs `y`, a position `i` and two
openings `(x, π)`, `(x', π')`. For the Merkle tree, a collision of the underlying hash function
`h` gives such an output, and at fixed parameters a cheap machine can hard-wire one. As for
collision resistance (Section 8.1.1, Definition 8.2), all algorithms therefore run under a system
parameter `Λ ←R S(λ)` produced by the implementation's generator `S` (the book's name `P` is the
prover) and given to the adversary. A scheme that needs none lets `S` output the empty word.

**Spaces.** Data items `X = {0,1}^a` (`itemLen`), data sets `T = (x₁, …, xₙ) ∈ Xⁿ` (`size = n`),
given to the algorithms as the word `encodeTuple [x₁, …, xₙ]`; positions `1 ≤ i ≤ n`, given as
`1^i`; digests `Y = {0,1}^t` (`digestLen`). Proofs are the implementation's.

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `S` | — | `Λ` | yes |
| `H` | `Λ`, `T` | `y` | no |
| `P` | `Λ`, `i`, `x`, `T` | `π` | no |
| `V` | `Λ`, `i`, `x`, `y`, `π` | `accept` | no |

Each receives first `(1^λ, 1^n, 1^a, 1^t)`. `V` accepts when it outputs `[true]`.

**Propositions.**

1. `Correct` (Definition 8.3): for every `Λ` that `S` may output, every `T ∈ Xⁿ` and every
   `1 ≤ i ≤ n`, `H(Λ, T) ∈ Y` and `V(Λ, i, xᵢ, H(Λ, T), P(Λ, i, xᵢ, T)) = accept`, each with
   probability `1`.
2. `Secure` with `λ` bits (Attack Game 8.2): `Λ ←R S`; the adversary `A : Machine` runs on
   `encodeTuple [(1^λ, 1^n, 1^a, 1^t), Λ]` and outputs `encodeTuple [y, 1^i, x, π, x', π']`; it
   wins if `y ∈ Y`, `1 ≤ i ≤ n`, `x, x' ∈ X`, `x ≠ x'` and
   `V(Λ, i, x, y, π) = V(Λ, i, x', y, π') = accept`. For every adversary,
   `2^λ · ADSadv[A, D] ≤ cost A`.

**Cost.** One run each of `S`, `H`, `P` and `V` at their worst-case steps, plus their
description lengths.

**Parameter conditions.** With `digestLen ≥ size · itemLen` the data set itself (`y = T`, empty
proofs) is a perfectly secure digest, and with `size = 0` or `itemLen = 0` no two distinct items
exist so security is vacuous: the instantiation takes `itemLen ≥ 1`, `size ≥ 1` and
`digestLen < size · itemLen`.

**Modelling choices.** The system parameter `Λ` (above). Fixed-length data items and digests (the
propositions read `X` and `Y`; without the bound on `Y` the data set itself would be a secure
digest). Book positions `i ∈ {1, …, n}` are the unary words `1^i`.
-/

namespace Foundations

open SigabaNeo

namespace ADS

/-- The parameters of an authenticated data structure scheme. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `n`: data sets are sequences of `n` items. -/
  size : ℕ
  /-- `a`: data items lie in `X = {0,1}^a`. -/
  itemLen : ℕ
  /-- `t`: digests lie in `Y = {0,1}^t`. -/
  digestLen : ℕ

/-- The algorithms: `S` (`0`), `H` (`1`), `P` (`2`) and `V` (`3`). -/
abbrev Alg := Fin 4

/-- `S`, the system parameter generator, algorithm `0`. -/
def Alg.setup : Alg := 0

/-- `H`, the hashing algorithm, algorithm `1`. -/
def Alg.hash : Alg := 1

/-- `P`, the prover, algorithm `2`. -/
def Alg.prove : Alg := 2

/-- `V`, the verifier, algorithm `3`. -/
def Alg.verify : Alg := 3

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.setup then
    { name := "S", inputs := [], outputs := ["Λ"], randomized := true }
  else if a = Alg.hash then
    { name := "H", inputs := ["Λ", "T"], outputs := ["y"], randomized := false }
  else if a = Alg.prove then
    { name := "P", inputs := ["Λ", "i", "x", "T"], outputs := ["π"], randomized := false }
  else
    { name := "V", inputs := ["Λ", "i", "x", "y", "π"], outputs := ["accept"],
      randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^n, 1^a, 1^t)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.size, unary p.itemLen, unary p.digestLen]

/-- `x` is a data item: `x ∈ X = {0,1}^a`. -/
def IsItem (p : Params) (x : List Bool) : Prop := x.length = p.itemLen

/-- `T` is a data set: a sequence of `n` items. -/
def IsDataSet (p : Params) (T : List (List Bool)) : Prop :=
  T.length = p.size ∧ ∀ x ∈ T, IsItem p x

/-- `w` is a position: the word `1^i` with `1 ≤ i ≤ n`. -/
def IsPos (p : Params) (w : List Bool) : Prop :=
  w = unary w.length ∧ 1 ≤ w.length ∧ w.length ≤ p.size

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- The law of the system parameter `Λ ←R S(λ)`. -/
noncomputable def setup : PMF (List Bool) :=
  out1 impl Alg.setup (paramsWord p) []

/-- `H(Λ, T)`: the law of the digest (a point mass). -/
noncomputable def hash (Λ : List Bool) (T : List (List Bool)) : PMF (List Bool) :=
  out1 impl Alg.hash (paramsWord p) [Λ, encodeTuple T]

/-- `P(Λ, i, x, T)`: the law of the proof (a point mass). -/
noncomputable def prove (Λ : List Bool) (i : ℕ) (x : List Bool) (T : List (List Bool)) :
    PMF (List Bool) :=
  out1 impl Alg.prove (paramsWord p) [Λ, unary i, x, encodeTuple T]

/-- `V(Λ, i, x, y, π)` with the position given as a word: whether it accepts (a point mass). -/
noncomputable def verify (Λ iw x y π : List Bool) : PMF Bool :=
  (out1 impl Alg.verify (paramsWord p) [Λ, iw, x, y, π]).map fun v => decide (v = encBit true)

/-- The law of `V(Λ, i, xᵢ, H(Λ, T), P(Λ, i, xᵢ, T))`, for a position `1 ≤ i ≤ n`. -/
noncomputable def honestLaw (Λ : List Bool) (T : List (List Bool)) (i : ℕ) : PMF Bool :=
  let x := T.getD (i - 1) []
  (hash p impl Λ T).bind fun y =>
    (prove p impl Λ i x T).bind fun π => verify p impl Λ (unary i) x y π

end Algorithms

/-- Correctness (Definition 8.3): for every system parameter `S` may output, every data set and
every position, `H` outputs a digest in `Y` and the honest proof of `xᵢ` is accepted, each with
probability `1`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ (Λ : List Bool) (T : List (List Bool)), Λ ∈ (setup p impl).support → IsDataSet p T →
    prob (hash p impl Λ T) (fun y => y.length = p.digestLen) = 1 ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ p.size → honestLaw p impl Λ T i true = 1

/-! ### Security (Attack Game 8.2) -/

/-- Whether `(y, i, x, π, x', π')` proves two different items at one position. -/
noncomputable def isDoubleProof (p : Params) (impl : Impl sig) (Λ y iw x π x' π' : List Bool) :
    PMF Bool := by
  classical
  exact
    if y.length = p.digestLen ∧ IsPos p iw ∧ IsItem p x ∧ IsItem p x' ∧ x ≠ x' then
      (verify p impl Λ iw x y π).bind fun v => (verify p impl Λ iw x' y π').map fun v' => v && v'
    else PMF.pure false

/-- The experiment of Attack Game 8.2: `Λ ←R S(λ)`, the adversary runs on the parameters and `Λ`
and outputs `(y, i, x, π, x', π')`; the result is whether it wins. -/
noncomputable def adsExp (p : Params) (impl : Impl sig) (A : Machine) : PMF Bool :=
  (setup p impl).bind fun Λ =>
    (A.run (encodeTuple [paramsWord p, Λ])).bind fun out =>
      match decodeArgs 6 out with
      | some [y, iw, x, π, x', π'] => isDoubleProof p impl Λ y iw x π x' π'
      | _ => PMF.pure false

/-- Security with `λ` bits (Definition 8.4): every adversary has `cost / ADSadv ≥ 2^λ`. -/
def Secure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (prob (adsExp p impl A) fun w => w = true)

/-- The cost: one run each of `S`, `H`, `P` and `V` at their worst-case steps, plus the
description length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.setup).time + (impl.machine Alg.hash).time +
    (impl.machine Alg.prove).time + (impl.machine Alg.verify).time +
    ((impl.machine Alg.setup).descLen + (impl.machine Alg.hash).descLen +
      (impl.machine Alg.prove).descLen + (impl.machine Alg.verify).descLen)

end ADS

/-- A secure authenticated data structure scheme at the parameters `p` (Definitions 8.3 and 8.4):
correctness (`0`) and security (`1`). -/
def ADS (p : ADS.Params) : Primitive where
  Params := ADS.Params
  params := p
  encodeParams := ADS.paramsWord
  Alg := ADS.Alg
  sig := ADS.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then ADS.Correct p impl else ADS.Secure p impl
  cost _ impl := ADS.cost impl

end Foundations
