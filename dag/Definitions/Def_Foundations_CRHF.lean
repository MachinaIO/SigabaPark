import Definitions.Def_Foundations_Game

/-!
# Hash functions: collision resistance and target collision resistance

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 8. Two primitives:

* `CRHash p`: **collision resistance** (Attack Game 8.1 and Definition 8.1, p. 290), in the
  formulation of Section 8.1.1 (Definition 8.2 and Fig. 8.3, pp. 290–291): the hash function is
  parameterized by a system parameter `Λ ←R P(λ)`, which the adversary receives;
* `TCRHash p`: **target collision resistance** of a keyed hash function (Attack Game 8.5 and
  Definition 8.7, pp. 337–338).

## Collision resistance

**Why a system parameter.** The book observes (p. 290) that a keyless `H` at fixed parameters
always has a collision `(m₀, m₁)`, so the adversary that prints it breaks Definition 8.1; it
resolves this with the system parameter `Λ ←R P(λ)` of Section 8.1.1, which the adversary is
given, so that a collision must be computed as a function of `Λ` (footnote 1, p. 290: equivalently
a random public key given to the adversary). Here adversaries are explicit machines charged for
their description length, so the hard-wired collision finder costs only about `2·|m|` bits; the
system parameter is what makes the notion satisfiable. The implementation supplies the
parameter generator `P` (randomized, any law; an implementation whose `P` is constant is keyless
and is broken by a hard-wired collision as soon as its messages are shorter than `2^λ` bits).

**Spaces.** Messages `M`: the words whose length lies in `msgLens`. Digests `T = {0,1}^t`
(`digestLen`); the definition only makes sense for `|M| > |T|`, which the parameters choose.

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `P` | — | `Λ` | yes |
| `H` | `Λ`, `m` | `h` | no |

Each receives first the parameters `(1^λ, msgLens, 1^t)`.

**Propositions.**

1. `WellDefined`: for every `Λ` that `P` may output and every `m ∈ M`, `H(Λ, m) ∈ T`
   (Definition 8.2, item 2).
2. `CollisionResistant` with `λ` bits: the adversary `A : Machine` runs on
   `encodeTuple [(1^λ, msgLens, 1^t), Λ]` for `Λ ←R P` and outputs `encodeTuple [m₀, m₁]`; it
   wins if `m₀, m₁ ∈ M`, `m₀ ≠ m₁` and `H(Λ, m₀) = H(Λ, m₁)`. For every adversary,
   `2^λ · CRadv[A, H] ≤ cost A`.

**Cost.** One run each of `P` and `H` at their worst-case steps, plus their description lengths.

## Target collision resistance

**Spaces.** Keys `K = {0,1}^ℓ` (`keyLen`), uniform (`k ←R K`); messages `M` as above; digests
`T = {0,1}^t`.

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `H` | `k`, `m` | `h` | no |

Each receives first `(1^λ, 1^ℓ, msgLens, 1^t)`.

**Propositions.**

1. `WellDefined`: `H(k, m) ∈ T` for every `k ∈ K` and `m ∈ M`.
2. `TargetCollisionResistant` with `λ` bits (Attack Game 8.5): the adversary `A : Machine 1` sends
   `m₀ ∈ M` on its channel; the challenger draws `k ←R K` and answers `k` (later and malformed
   queries are answered with the empty word); `A` outputs `m₁`. It wins if `m₁ ∈ M`, `m₀ ≠ m₁`
   and `H(k, m₀) = H(k, m₁)`. For every adversary, `2^λ · TCRadv[A, H] ≤ cost A`.

**Cost.** The worst-case steps of `H` plus its description length.

**Modelling choices.** Digest spaces are fixed-length parameters (the propositions read them:
without `T` the identity would be collision resistant). The winning messages must lie in `M` (the
book has the adversary output messages in `M`). The adversary's output word `encodeTuple [m₀, m₁]`
is decoded with `decodeArgs`; any other output loses.
-/

namespace Foundations

open SigabaNeo

namespace CRHash

/-- The parameters of a collision resistant hash function. -/
structure Params where
  /-- `λ`: the bits of security of collision resistance. -/
  secBits : ℕ
  /-- The message space `M`: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- `t`: digests lie in `T = {0,1}^t`. -/
  digestLen : ℕ

/-- The algorithms: `P` (`0`) and `H` (`1`). -/
abbrev Alg := Fin 2

/-- `P`, the system parameter generator, algorithm `0`. -/
def Alg.setup : Alg := 0

/-- `H`, the hash function, algorithm `1`. -/
def Alg.hash : Alg := 1

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.setup then
    { name := "P", inputs := [], outputs := ["Λ"], randomized := true }
  else
    { name := "H", inputs := ["Λ", "m"], outputs := ["h"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, msgLens, 1^t)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, encFinset p.msgLens, unary p.digestLen]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- The law of the system parameter `Λ ←R P(λ)`. -/
noncomputable def setup : PMF (List Bool) :=
  out1 impl Alg.setup (paramsWord p) []

/-- `H(Λ, m)`: the law of the digest (a point mass: `H` is deterministic). -/
noncomputable def hash (Λ m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.hash (paramsWord p) [Λ, m]

end Algorithms

/-- `H` maps messages into `T = {0,1}^t` under every system parameter `P` may output. -/
def WellDefined (p : Params) (impl : Impl sig) : Prop :=
  ∀ Λ m : List Bool, Λ ∈ (setup p impl).support → IsMsg p m →
    prob (hash p impl Λ m) (fun h => h.length = p.digestLen) = 1

/-! ### Collision resistance (Attack Game 8.1, asymptotic version of Fig. 8.3) -/

/-- Whether a pair of words is a collision for `H(Λ, ·)` within `M`. -/
noncomputable def isCollision (p : Params) (impl : Impl sig) (Λ m₀ m₁ : List Bool) : PMF Bool :=
  if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀ ≠ m₁ then
    (hash p impl Λ m₀).bind fun h₀ => (hash p impl Λ m₁).map fun h₁ => decide (h₀ = h₁)
  else PMF.pure false

/-- The experiment of Attack Game 8.1: `Λ ←R P(λ)`, the adversary runs on the parameters and `Λ`
and outputs `(m₀, m₁)`; the result is whether it found a collision. -/
noncomputable def crExp (p : Params) (impl : Impl sig) (A : Machine) : PMF Bool :=
  (setup p impl).bind fun Λ =>
    (A.run (encodeTuple [paramsWord p, Λ])).bind fun out =>
      match decodeArgs 2 out with
      | some [m₀, m₁] => isCollision p impl Λ m₀ m₁
      | _ => PMF.pure false

/-- Collision resistance with `λ` bits (Definition 8.1): every adversary has
`cost / CRadv ≥ 2^λ`. -/
def CollisionResistant (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (prob (crExp p impl A) fun w => w = true)

/-- The cost: one run each of `P` and `H` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.setup).time + (impl.machine Alg.hash).time +
    ((impl.machine Alg.setup).descLen + (impl.machine Alg.hash).descLen)

end CRHash

/-- A collision resistant hash function at the parameters `p` (Definition 8.1 in the system
parameter formulation of Section 8.1.1): well-definedness (`0`) and collision resistance (`1`). -/
def CRHash (p : CRHash.Params) : Primitive where
  Params := CRHash.Params
  params := p
  encodeParams := CRHash.paramsWord
  Alg := CRHash.Alg
  sig := CRHash.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then CRHash.WellDefined p impl else CRHash.CollisionResistant p impl
  cost _ impl := CRHash.cost impl

namespace TCRHash

/-- The parameters of a keyed hash function. -/
structure Params where
  /-- `λ`: the bits of security of target collision resistance. -/
  secBits : ℕ
  /-- `ℓ`: keys are uniform in `K = {0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space `M`: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- `t`: digests lie in `T = {0,1}^t`. -/
  digestLen : ℕ

/-- The only algorithm: `H` (`0`). -/
abbrev Alg := Fin 1

/-- `H`, the keyed hash function, algorithm `0`. -/
def Alg.hash : Alg := 0

/-- The signature of the algorithm. -/
def sig (_ : Alg) : AlgSig :=
  { name := "H", inputs := ["k", "m"], outputs := ["h"], randomized := false }

/-- The encoded parameters given to `H`: `(1^λ, 1^ℓ, msgLens, 1^t)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens, unary p.digestLen]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

/-- `H(k, m)`: the law of the digest (a point mass: `H` is deterministic). -/
noncomputable def hash (p : Params) (impl : Impl sig) (k m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.hash (paramsWord p) [k, m]

/-- `H` maps every key and message into `T = {0,1}^t`. -/
def WellDefined (p : Params) (impl : Impl sig) : Prop :=
  ∀ k m : List Bool, k.length = p.keyLen → IsMsg p m →
    prob (hash p impl k m) (fun h => h.length = p.digestLen) = 1

/-! ### Target collision resistance (Attack Game 8.5) -/

/-- The TCR challenger: the first query that is a message `m₀ ∈ M` is answered with a fresh
key `k ←R K`; the state records `(m₀, k)`. Later and malformed queries get the empty word. -/
noncomputable def tcrOracle (p : Params) :
    Fin 1 × List Bool → StateT (Option (List Bool × List Bool)) PMF (List Bool) := fun q st =>
  match st with
  | some _ => PMF.pure ([], st)
  | none =>
    if IsMsg p q.2 then (uniformWord p.keyLen).map fun k => (k, some (q.2, k))
    else PMF.pure ([], st)

/-- The experiment of Attack Game 8.5; the result is whether the adversary wins: it committed to
`m₀`, received `k`, and output `m₁ ∈ M` with `m₁ ≠ m₀` and `H(k, m₀) = H(k, m₁)`. -/
noncomputable def tcrExp (p : Params) (impl : Impl sig) (A : Machine 1) : PMF Bool :=
  (A.runWith (tcrOracle p) (paramsWord p) none).bind fun r =>
    match r.2 with
    | none => PMF.pure false
    | some (m₀, k) =>
      if IsMsg p r.1 ∧ r.1 ≠ m₀ then
        (hash p impl k m₀).bind fun h₀ => (hash p impl k r.1).map fun h₁ => decide (h₀ = h₁)
      else PMF.pure false

/-- Target collision resistance with `λ` bits (Definition 8.7): every adversary has
`cost / TCRadv ≥ 2^λ`. -/
def TargetCollisionResistant (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (tcrExp p impl A) fun w => w = true)

/-- The cost: one run of `H` at its worst-case steps, plus its description length. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.hash).time + (impl.machine Alg.hash).descLen

end TCRHash

/-- A target collision resistant keyed hash function at the parameters `p` (Definition 8.7):
well-definedness (`0`) and target collision resistance (`1`). -/
def TCRHash (p : TCRHash.Params) : Primitive where
  Params := TCRHash.Params
  params := p
  encodeParams := TCRHash.paramsWord
  Alg := TCRHash.Alg
  sig := TCRHash.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then TCRHash.WellDefined p impl else TCRHash.TargetCollisionResistant p impl
  cost _ impl := TCRHash.cost impl

end Foundations
