import Definitions.Def_Foundations_Sigma

/-!
# Non-interactive proof systems

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 20.3: a non-interactive
proof system `Φ = (GenPrf, VrfyPrf)` for an effective relation `R ⊆ X × Y` (Definition 20.3,
p. 833) and its **soundness** (Attack Game 20.2 and Definition 20.4, p. 834). The primitive
`NIProof R p` asks for completeness and soundness. The relation is `Foundations.SigmaProtocol.Relation`
(Definition 19.2); `L_R` is `Relation.InL` (Definition 20.1, p. 823).

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `GenPrf` | `x`, `y` | `π` | yes |
| `VrfyPrf` | `y`, `π` | `b` | no |

Each receives first the parameters `(1^λ, desc)`. `VrfyPrf` outputs `accept` as the word `[true]`.
The proof space `PS` is the implementation's.

**Propositions.**

1. `Correct` (Definition 20.3): for every `(x, y) ∈ R`, every output of `GenPrf(x, y)` is a valid
   proof for `y`.
2. `Sound` with `λ` bits (Attack Game 20.2): every adversary `A : Machine`, which outputs
   `encodeTuple [y*, π*]`, has `2^λ · Pr[VrfyPrf(y*, π*) = accept ∧ y* ∉ L_R] ≤ cost A`.

**What is not modelled, and why.** The book defines non-interactive zero knowledge (Attack
Game 20.3, Definition 20.5, p. 836) **only in the random oracle model**: `GenPrf` and `VrfyPrf`
query a hash function `H : U → C` modelled as a random function `O ←R Funs[U, C]`, and the
simulator answers both the proof queries and the random-oracle queries (Section 20.3.5 explains
why a simulator without this "insider advantage" cannot work). The algorithms of a Sigaba Neo
implementation are machines without oracle channels (`Impl`), and a random function on `U` cannot
be given to them as an input word of manageable size, so neither the Fiat–Shamir proof systems
(Section 20.3.3, whose `GenPrf` and `VrfyPrf` call `H`) nor niZK can be stated faithfully here.
Soundness is accordingly stated in the plain model (Attack Game 20.2 without oracles), where it is
the book's statement verbatim; Theorem 20.2 proves it for Fiat–Shamir only in the random oracle
model. Note that without a random oracle (or common reference string) soundness alone is achieved
by trivial systems (`π = x` with `VrfyPrf` checking `R`), so this primitive is mainly a building
block. Special computational HVZK (Section 20.4.2, Definition 20.6) is a property of Sigma
protocols and is in `Def_Foundations_Sigma` (`SigmaProtocolCHVZK`).

**Parameter conditions and strength.** The soundness game is keyless (the relation's description
is fixed and there is no common reference string), so a machine that prints a valid proof of a
false statement wins with probability `1` at a cost of about `90` times the length of `(y, π)`.
Soundness with `λ` bits therefore means that no accepted proof of a false statement of length below
about `2^λ / 90` bits exists: essentially perfect soundness, not computational soundness. A
computationally sound argument cannot be an instance; that would need a randomized
CRS/system-parameter algorithm given to the adversary (as `Def_Foundations_CRHF` does), which the
book's Attack Game 20.2 does not have.

**Cost.** The steps of one run each of `GenPrf` and `VrfyPrf` at their worst case, plus the
description length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace NIProof

/-- The parameters of a non-interactive proof system. -/
structure Params where
  /-- `λ`: the bits of security of soundness. -/
  secBits : ℕ

/-- The algorithms: `GenPrf` (`0`) and `VrfyPrf` (`1`). -/
abbrev Alg := Fin 2

/-- `GenPrf`, the algorithm `0`. -/
def Alg.prove : Alg := 0

/-- `VrfyPrf`, the algorithm `1`. -/
def Alg.verify : Alg := 1

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.prove then
    { name := "GenPrf", inputs := ["x", "y"], outputs := ["π"], randomized := true }
  else
    { name := "VrfyPrf", inputs := ["y", "π"], outputs := ["b"], randomized := false }

variable (R : SigmaProtocol.Relation)

/-- The encoded parameters given to every algorithm: `(1^λ, desc)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, R.desc]

section Algorithms

variable {R} (p : Params) (impl : Impl sig)

/-- `GenPrf(x, y)`: the law of the proof. -/
noncomputable def prove (x : R.X) (y : R.Y) : PMF (List Bool) :=
  out1 impl Alg.prove (paramsWord R p) [R.encX x, R.encY y]

/-- `VrfyPrf(y, π)`: the law of the decision (a point mass: `VrfyPrf` is deterministic). -/
noncomputable def verify (y : R.Y) (π : List Bool) : PMF (List Bool) :=
  out1 impl Alg.verify (paramsWord R p) [R.encY y, π]

/-- `π` is a valid proof for `y`: `VrfyPrf(y, π) = accept`. -/
def Valid (y : R.Y) (π : List Bool) : Prop :=
  verify p impl y π (encBit true) = 1

end Algorithms

/-- Completeness (Definition 20.3): for every `(x, y) ∈ R`, `GenPrf(x, y)` always outputs a valid
proof for `y`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ π ∈ (prove p impl x y).support, Valid p impl y π

/-- The adversary's output `encodeTuple [y*, π*]` is a valid proof of a false statement. -/
def Wins (p : Params) (impl : Impl sig) (out : List Bool) : Prop :=
  ∃ (y : R.Y) (π : List Bool), decodeArgs 2 out = some [R.encY y, π] ∧ ¬ R.InL y ∧
    Valid p impl y π

/-- Soundness with `λ` bits (Definition 20.4): every adversary has `cost / niSndadv ≥ 2^λ`. -/
def Sound (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (prob (A.run (paramsWord R p)) (Wins R p impl))

/-- The cost: one run each of `GenPrf` and `VrfyPrf` at their worst-case steps, plus the
description length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.prove).time + (impl.machine Alg.verify).time +
    ((impl.machine Alg.prove).descLen + (impl.machine Alg.verify).descLen)

end NIProof

/-- A sound non-interactive proof system for `R` at the parameters `p`: completeness (`0`) and
soundness with `λ` bits (`1`). -/
def NIProof (R : SigmaProtocol.Relation) (p : NIProof.Params) : Primitive where
  Params := NIProof.Params
  params := p
  encodeParams := NIProof.paramsWord R
  Alg := NIProof.Alg
  sig := NIProof.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then NIProof.Correct R p impl else NIProof.Sound R p impl
  cost _ impl := NIProof.cost impl

end Foundations
