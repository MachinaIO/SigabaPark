import Definitions.Def_Foundations_Game

/-!
# Commitment schemes: correctness, hiding and binding

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 8.12, pp. 344–345: a
commitment scheme `C = (C, V)` for a finite message space `M`, its correctness property, the
**binding** advantage `BINDadv[A, C]`, the **hiding** experiments with advantage `HIDadv[A, C]`,
and Definition 8.8 (p. 344): the scheme is secure if it is both hiding and binding.

**System parameter.** The book's `C` and `V` take no key. Binding is a search game like collision
resistance, and the book's hash-based scheme `C(m) = (H(m, o), o)` (p. 346) is binding exactly
when `H` is collision resistant; at fixed parameters such a scheme has a pair of openings that a
cheap machine can hard-wire. As for collision resistance (Section 8.1.1, Definition 8.2), all
algorithms therefore run under a system parameter `Λ ←R P(λ)` produced by the implementation's
generator `P` and given to the adversary. A scheme that needs none lets `P` output the empty
word; this recovers the book's keyless syntax.

**Spaces.** Messages `M`: the words whose length lies in `msgLens`. Commitment and opening strings
are the implementation's.

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `P` | — | `Λ` | yes |
| `C` | `Λ`, `m` | `c`, `o` | yes |
| `V` | `Λ`, `m`, `c`, `o` | `accept` | no |

Each receives first `(1^λ, msgLens)`. `V` accepts when it outputs the word `[true]`; every other
output is `reject`.

**Propositions.**

1. `Correct`: for every `Λ` that `P` may output and every `m ∈ M`, if `(c, o) ←R C(Λ, m)` then
   `V(Λ, m, c, o) = accept` with probability `1`.
2. `Hiding` with `λ` bits: in Experiment `b`, `Λ ←R P`; the adversary `A : Machine 1` runs on
   `encodeTuple [(1^λ, msgLens), Λ]`, sends `encodeTuple [m₀, m₁]` with `m₀, m₁ ∈ M`; the
   challenger computes `(c, o) ←R C(Λ, m_b)` and sends `c` (later and malformed queries get the
   empty word). For every adversary, `2^λ · HIDadv[A, C]² ≤ cost A`.
3. `Binding` with `λ` bits: `Λ ←R P`; the adversary `A : Machine` runs on the same input and
   outputs `encodeTuple [c, m₁, o₁, m₂, o₂]`; it wins if `m₁, m₂ ∈ M`, `m₁ ≠ m₂` and
   `V(Λ, m₁, c, o₁) = V(Λ, m₂, c, o₂) = accept`. For every adversary,
   `2^λ · BINDadv[A, C] ≤ cost A`.

**Cost.** One run each of `P`, `C` and `V` at their worst-case steps, plus their description
lengths.

**Parameter conditions.** With `|M| ≤ 1` (`msgLens = ∅` or `msgLens = {0}`) binding cannot be
broken and hiding is trivial, so `c = m` is an instance; the instantiation must take `|M| ≥ 2`.

**Modelling choices.** The system parameter `Λ` (above). The binding adversary's messages must lie
in `M` (the book's `V` is only defined on `M`). The hiding game does not require `|m₀| = |m₁|`,
as in the book; a scheme whose message space has several lengths must hide the length too.
-/

namespace Foundations

open SigabaNeo

namespace Commitment

/-- The parameters of a commitment scheme. -/
structure Params where
  /-- `λ`: the bits of security of hiding and binding. -/
  secBits : ℕ
  /-- The message space `M`: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ

/-- The algorithms: `P` (`0`), `C` (`1`) and `V` (`2`). -/
abbrev Alg := Fin 3

/-- `P`, the system parameter generator, algorithm `0`. -/
def Alg.setup : Alg := 0

/-- `C`, the commitment algorithm, algorithm `1`. -/
def Alg.commit : Alg := 1

/-- `V`, the verification algorithm, algorithm `2`. -/
def Alg.verify : Alg := 2

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.setup then
    { name := "P", inputs := [], outputs := ["Λ"], randomized := true }
  else if a = Alg.commit then
    { name := "C", inputs := ["Λ", "m"], outputs := ["c", "o"], randomized := true }
  else
    { name := "V", inputs := ["Λ", "m", "c", "o"], outputs := ["accept"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, encFinset p.msgLens]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- The law of the system parameter `Λ ←R P(λ)`. -/
noncomputable def setup : PMF (List Bool) :=
  out1 impl Alg.setup (paramsWord p) []

/-- `C(Λ, m)`: the law of the pair `(c, o)`. -/
noncomputable def commit (Λ m : List Bool) : PMF (List Bool × List Bool) :=
  out2 impl Alg.commit (paramsWord p) [Λ, m]

/-- `V(Λ, m, c, o)`: whether it accepts (a point mass: `V` is deterministic). -/
noncomputable def verify (Λ m c o : List Bool) : PMF Bool :=
  (out1 impl Alg.verify (paramsWord p) [Λ, m, c, o]).map fun v => decide (v = encBit true)

/-- The law of `V(Λ, m, C(Λ, m))`. -/
noncomputable def openLaw (Λ m : List Bool) : PMF Bool :=
  (commit p impl Λ m).bind fun co => verify p impl Λ m co.1 co.2

/-- The input of the adversaries: the parameters and the system parameter `Λ`. -/
def advInput (Λ : List Bool) : List Bool :=
  encodeTuple [paramsWord p, Λ]

end Algorithms

/-- Correctness: an honest opening is accepted with probability `1`, for every system parameter
`P` may output and every message. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ Λ m : List Bool, Λ ∈ (setup p impl).support → IsMsg p m → openLaw p impl Λ m true = 1

/-! ### Hiding -/

/-- The hiding challenger of Experiment `b`, under the system parameter `Λ`: the first
well-formed query `(m₀, m₁)` is answered with the commitment string `c` of `(c, o) ←R C(Λ, m_b)`;
the state records whether it was answered. -/
noncomputable def hidOracle (p : Params) (impl : Impl sig) (b : Bool) (Λ : List Bool) :
    Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun q done =>
  if done then PMF.pure ([], done) else
    match decodeArgs 2 q.2 with
    | some [m₀, m₁] =>
      if IsMsg p m₀ ∧ IsMsg p m₁ then
        (commit p impl Λ (if b then m₁ else m₀)).map fun co => (co.1, true)
      else PMF.pure ([], done)
    | _ => PMF.pure ([], done)

/-- Experiment `b` of the hiding game: `Λ ←R P(λ)`, then the adversary runs on the parameters and
`Λ` against the challenger. -/
noncomputable def hidExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 1) :
    PMF (List Bool × Bool) :=
  (setup p impl).bind fun Λ => A.runWith (hidOracle p impl b Λ) (advInput p Λ) false

/-- Hiding with `λ` bits: every adversary has `cost / HIDadv² ≥ 2^λ`. -/
def Hiding (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (hidExp p impl false A))
      (outputsOne (hidExp p impl true A))

/-! ### Binding -/

/-- Whether `(c, m₁, o₁, m₂, o₂)` opens `c` to two different messages of `M`. -/
noncomputable def isDoubleOpening (p : Params) (impl : Impl sig) (Λ c m₁ o₁ m₂ o₂ : List Bool) :
    PMF Bool :=
  if IsMsg p m₁ ∧ IsMsg p m₂ ∧ m₁ ≠ m₂ then
    (verify p impl Λ m₁ c o₁).bind fun v₁ => (verify p impl Λ m₂ c o₂).map fun v₂ => v₁ && v₂
  else PMF.pure false

/-- The binding experiment: `Λ ←R P(λ)`, the adversary outputs `(c, m₁, o₁, m₂, o₂)`; the result
is whether it opened `c` to two different messages. -/
noncomputable def bindExp (p : Params) (impl : Impl sig) (A : Machine) : PMF Bool :=
  (setup p impl).bind fun Λ =>
    (A.run (advInput p Λ)).bind fun out =>
      match decodeArgs 5 out with
      | some [c, m₁, o₁, m₂, o₂] => isDoubleOpening p impl Λ c m₁ o₁ m₂ o₂
      | _ => PMF.pure false

/-- Binding with `λ` bits: every adversary has `cost / BINDadv ≥ 2^λ`. -/
def Binding (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (prob (bindExp p impl A) fun w => w = true)

/-- The cost: one run each of `P`, `C` and `V` at their worst-case steps, plus the description
length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.setup).time + (impl.machine Alg.commit).time +
    (impl.machine Alg.verify).time +
    ((impl.machine Alg.setup).descLen + (impl.machine Alg.commit).descLen +
      (impl.machine Alg.verify).descLen)

end Commitment

/-- A secure commitment scheme at the parameters `p` (Definition 8.8): correctness (`0`), hiding
(`1`) and binding (`2`). -/
def Commitment (p : Commitment.Params) : Primitive where
  Params := Commitment.Params
  params := p
  encodeParams := Commitment.paramsWord
  Alg := Commitment.Alg
  sig := Commitment.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then Commitment.Correct p impl
    else if i = 1 then Commitment.Hiding p impl
    else Commitment.Binding p impl
  cost _ impl := Commitment.cost impl

end Foundations
