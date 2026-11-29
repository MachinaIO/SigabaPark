import Definitions.Def_Foundations_Game

/-!
# Trapdoor function schemes: one-wayness, with an image oracle, and partial one-wayness

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6): a trapdoor function scheme
`T = (G, F, I)` defined over `(X, Y)` (Definition 10.2, p. 400–401; Definition 10.4, p. 402–403).
Three primitives share its syntax:

* `TDF p`: correctness and **one-wayness** (Attack Game 10.2 and Definition 10.3, p. 401);
* `TDFImageOracle p`: correctness and **one-wayness given an image oracle** (Attack Game 12.2 and
  Definition 12.3, p. 475);
* `PartialOneWayTDF f p`: correctness and **partial one-wayness with respect to `f`** (Attack
  Game 12.7, p. 509, and Definition 12.9, p. 510).

**The domain `X` and how `x` is sampled.** In Definition 10.4, `X` is a family `X_{λ,Λ}` that is
"efficiently recognizable and sampleable", and the attack games draw `x ←R X` uniformly. The
book's main example does not fit a domain fixed before the key: RSA (Section 10.3, p. 403) has
`X = Z_n` with `n` in `pk`. We therefore let the implementation provide a fourth, randomized
algorithm `Samp(pk)`, the efficient sampler of Definition 10.4 item 1 with the key as input, and
take the domain of `F(pk, ·)` to be the support of `Samp(pk)`:

* correctness quantifies over every `x` that `Samp(pk)` may output (Definition 10.2: "for all
  `x ∈ X`");
* the games draw `x ← Samp(pk)` instead of exactly uniformly. Exact uniformity cannot be asked:
  a clocked machine with fair coins only produces dyadic probabilities, so no implementation could
  sample `Z_n` exactly uniformly and the primitive would be vacuous for RSA. The book itself
  allows `x` from an arbitrary efficiently sampleable distribution `P` in Attack Games 12.2 and
  12.6 (Exercise 12.12, p. 515), and the constructions that use a trapdoor function draw `x` with
  the same sampler as the game (key exchange, Fig. 10.1; `E_TDF`, Section 11.4).
* Non-vacuity: the sampler is public, so an adversary that runs `Samp(pk)` itself wins with
  probability `Σ_x Pr[Samp(pk) = x]²`; one-wayness with `λ` bits thus forces `Samp(pk)` to have
  high collision entropy, and a degenerate sampler (a fixed `x`, a tiny domain) is insecure.

`Y` is not fixed either: every word is a possible `y`, and `F`, `I` are the implementation's.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `G` | | `pk`, `sk` | yes |
| `F` | `pk`, `x` | `y` | no |
| `I` | `sk`, `y` | `x` | no |
| `Samp` | `pk` | `x` | yes |

Each receives first the parameters `(1^λ)`; the domain parameter `Λ` of Definition 10.4 is fixed
inside the implementation (for RSA, `ℓ` and `e`).

**Propositions.**

1. `Correct` (Definition 10.2; Definition 10.4, item 6): for every `(pk, sk)` that `G` may output
   and every `x` that `Samp(pk)` may output, `I(sk, F(pk, x)) = x`.
2. `OneWay` with `λ` bits (Attack Game 10.2): `(pk, sk) ← G()`, `x ← Samp(pk)`, `y ← F(pk, x)`; the
   adversary `A : Machine` gets `(1^λ, pk, y)` and outputs `x̂`; it wins if `x̂ = x`. For every
   adversary, `2^λ · OWadv[A, T] ≤ cost A`.
3. `ImageOracleOneWay` with `λ` bits (Attack Game 12.2): as above, but `A : Machine 1` may query
   any `ŷ` on its channel and is answered `[true]` ("yes") if `F(pk, I(sk, ŷ)) = ŷ` and `[false]`
   ("no") otherwise, literally the book's test. `2^λ · IOWadv[A, T] ≤ cost A`.
4. `PartialOneWay f` with `λ` bits (Attack Game 12.7): as in 2, but the adversary outputs `ẑ` and
   wins if `ẑ = f(x)`. `2^λ · POWadv[A, T, f] ≤ cost A`. The function `f : X → Z` (on words) is
   fixed outside the primitive, as the book fixes it outside the scheme; the book asks `f` to be
   efficiently computable, which is the user's obligation when choosing `f`. With `f = id` it is
   one-wayness (`partialOneWay_id`).

**Obligations on consumers.** A trapdoor function proved one-way here is one-way for its own
sampler `Samp`: a construction that draws `x` in another way (e.g. uniformly over a set it
defines itself) cannot use the primitive directly, and must draw `x ← Samp(pk)`. The image oracle
applies the book's test `F(pk, I(sk, ŷ)) = ŷ` to every word `ŷ`; since `Correct` requires `I(sk, ·)`
to map every word into `supp Samp(pk)` (Definition 10.2), the test answers "yes" exactly on the
images `F(pk, supp Samp(pk))`.
In `PartialOneWay f`, `f` reads the implementation's encoding of `x`, so the consuming
construction must apply `f` to the same encoding (e.g. for OAEP, "the rightmost bits").

**Cost.** The steps of one run each of `G`, `F`, `I` and `Samp` at their worst case, plus the
description length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace TDF

/-- The parameters of a trapdoor function scheme. -/
structure Params where
  /-- `λ`: the bits of security of one-wayness. -/
  secBits : ℕ

/-- The algorithms: `G` (`0`), `F` (`1`), `I` (`2`) and `Samp` (`3`). -/
abbrev Alg := Fin 4

/-- `G`, the algorithm `0`. -/
def Alg.keyGen : Alg := 0

/-- `F`, the algorithm `1`. -/
def Alg.eval : Alg := 1

/-- `I`, the algorithm `2`. -/
def Alg.invert : Alg := 2

/-- `Samp`, the algorithm `3`. -/
def Alg.samp : Alg := 3

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.keyGen then
    { name := "G", inputs := [], outputs := ["pk", "sk"], randomized := true }
  else if a = Alg.eval then
    { name := "F", inputs := ["pk", "x"], outputs := ["y"], randomized := false }
  else if a = Alg.invert then
    { name := "I", inputs := ["sk", "y"], outputs := ["x"], randomized := false }
  else
    { name := "Samp", inputs := ["pk"], outputs := ["x"], randomized := true }

/-- The encoded parameters given to every algorithm: `(1^λ)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits]

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `G()`: the law of `(pk, sk)`. -/
noncomputable def keyGen : PMF (List Bool × List Bool) :=
  out2 impl Alg.keyGen (paramsWord p) []

/-- `F(pk, x)` (a point mass: `F` is deterministic). -/
noncomputable def eval (pk x : List Bool) : PMF (List Bool) :=
  out1 impl Alg.eval (paramsWord p) [pk, x]

/-- `I(sk, y)` (a point mass: `I` is deterministic). -/
noncomputable def invert (sk y : List Bool) : PMF (List Bool) :=
  out1 impl Alg.invert (paramsWord p) [sk, y]

/-- `Samp(pk)`: the law of `x ← X`. -/
noncomputable def samp (pk : List Bool) : PMF (List Bool) :=
  out1 impl Alg.samp (paramsWord p) [pk]

end Algorithms

/-- Correctness: for every key pair `G` may output, (1) every `x` in the domain of `F(pk, ·)` (the
support of `Samp(pk)`) has `I(sk, F(pk, x)) = x`, and (2) `I(sk, ·)` maps every word into the
domain (Definition 10.2: `I` is a function `Y → X`). With (2), the image oracle's test
`F(pk, I(sk, ŷ)) = ŷ` holds exactly when `ŷ` is an image of the domain. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  (∀ pk sk x : List Bool, (pk, sk) ∈ (keyGen p impl).support → x ∈ (samp p impl pk).support →
    ((eval p impl pk x).bind (invert p impl sk)) x = 1) ∧
  (∀ pk sk y x : List Bool, (pk, sk) ∈ (keyGen p impl).support → x ∈ (invert p impl sk y).support →
    x ∈ (samp p impl pk).support)

/-- An instance of the one-wayness games. -/
structure Instance where
  /-- The public key. -/
  pk : List Bool
  /-- The secret key. -/
  sk : List Bool
  /-- The preimage `x`. -/
  x : List Bool
  /-- The image `y = F(pk, x)`. -/
  y : List Bool

/-- The challenger's draw: `(pk, sk) ← G()`, `x ← Samp(pk)`, `y ← F(pk, x)`. -/
noncomputable def draw (p : Params) (impl : Impl sig) : PMF Instance :=
  (keyGen p impl).bind fun keys =>
    (samp p impl keys.1).bind fun x =>
      (eval p impl keys.1 x).map fun y => { pk := keys.1, sk := keys.2, x := x, y := y }

/-- The adversary's input: `(1^λ, pk, y)`. -/
def view (p : Params) (t : Instance) : List Bool :=
  encodeTuple [paramsWord p, t.pk, t.y]

/-! ### One-wayness (Attack Game 10.2) and partial one-wayness (Attack Game 12.7) -/

/-- Attack Game 12.7: the law of the adversary's output `ẑ` with the target `f(x)`. Attack Game
10.2 is the case `f = id`. -/
noncomputable def powGame (f : List Bool → List Bool) (p : Params) (impl : Impl sig)
    (A : Machine) : PMF (List Bool × List Bool) :=
  (draw p impl).bind fun t => (A.run (view p t)).map fun z => (z, f t.x)

/-- `POWadv[A, T, f]`: the probability that `ẑ = f(x)`. -/
noncomputable def powAdv (f : List Bool → List Bool) (p : Params) (impl : Impl sig)
    (A : Machine) : ℝ :=
  prob (powGame f p impl A) fun r => r.1 = r.2

/-- `OWadv[A, T]`: the probability that `x̂ = x` in Attack Game 10.2. -/
noncomputable def owAdv (p : Params) (impl : Impl sig) (A : Machine) : ℝ :=
  powAdv id p impl A

/-- One-wayness with `λ` bits (Definition 10.3): every adversary has `cost / OWadv ≥ 2^λ`. -/
def OneWay (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (owAdv p impl A)

/-- Partial one-wayness with respect to `f` with `λ` bits (Definition 12.9): every adversary has
`cost / POWadv ≥ 2^λ`. -/
def PartialOneWay (f : List Bool → List Bool) (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (powAdv f p impl A)

/-! ### One-wayness given an image oracle (Attack Game 12.2) -/

/-- The image oracle with the key pair `(pk, sk)`: a query `ŷ` is answered `[true]` if
`F(pk, I(sk, ŷ)) = ŷ` and `[false]` otherwise (the book's test; by `Correct` (2) it decides
whether `ŷ` is an image). It keeps no state. -/
noncomputable def imageOracle (p : Params) (impl : Impl sig) (pk sk : List Bool) :
    Fin 1 × List Bool → StateT Unit PMF (List Bool) := fun q s =>
  ((invert p impl sk q.2).bind (eval p impl pk)).map fun y' => (encBit (decide (y' = q.2)), s)

/-- Attack Game 12.2: the law of the adversary's output `x̂` with the preimage `x`. -/
noncomputable def iowGame (p : Params) (impl : Impl sig) (A : Machine 1) :
    PMF (List Bool × List Bool) :=
  (draw p impl).bind fun t =>
    (A.runWith (imageOracle p impl t.pk t.sk) (view p t) ()).map fun r => (r.1, t.x)

/-- `IOWadv[A, T]`: the probability that `x̂ = x` in Attack Game 12.2. -/
noncomputable def iowAdv (p : Params) (impl : Impl sig) (A : Machine 1) : ℝ :=
  prob (iowGame p impl A) fun r => r.1 = r.2

/-- One-wayness given an image oracle with `λ` bits (Definition 12.3): every adversary has
`cost / IOWadv ≥ 2^λ`. -/
def ImageOracleOneWay (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (iowAdv p impl A)

/-- The cost: one run each of `G`, `F`, `I` and `Samp` at their worst-case steps, plus the
description length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.keyGen).time + (impl.machine Alg.eval).time +
    (impl.machine Alg.invert).time + (impl.machine Alg.samp).time +
    ((impl.machine Alg.keyGen).descLen + (impl.machine Alg.eval).descLen +
      (impl.machine Alg.invert).descLen + (impl.machine Alg.samp).descLen)

/-- Sanity: partial one-wayness with respect to the identity is one-wayness. -/
theorem partialOneWay_id (p : Params) (impl : Impl sig) :
    PartialOneWay id p impl ↔ OneWay p impl := Iff.rfl

end TDF

/-- A one-way trapdoor function scheme at the parameters `p`: correctness (`0`) and one-wayness
(`1`). -/
def TDF (p : TDF.Params) : Primitive where
  Params := TDF.Params
  params := p
  encodeParams := TDF.paramsWord
  Alg := TDF.Alg
  sig := TDF.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then TDF.Correct p impl else TDF.OneWay p impl
  cost _ impl := TDF.cost impl

/-- A trapdoor function scheme one way given an image oracle at the parameters `p`: correctness
(`0`) and one-wayness given an image oracle (`1`). -/
def TDFImageOracle (p : TDF.Params) : Primitive where
  Params := TDF.Params
  params := p
  encodeParams := TDF.paramsWord
  Alg := TDF.Alg
  sig := TDF.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then TDF.Correct p impl else TDF.ImageOracleOneWay p impl
  cost _ impl := TDF.cost impl

/-- A trapdoor function scheme partial one way with respect to `f` at the parameters `p`:
correctness (`0`) and partial one-wayness (`1`). -/
def PartialOneWayTDF (f : List Bool → List Bool) (p : TDF.Params) : Primitive where
  Params := TDF.Params
  params := p
  encodeParams := TDF.paramsWord
  Alg := TDF.Alg
  sig := TDF.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then TDF.Correct p impl else TDF.PartialOneWay f p impl
  cost _ impl := TDF.cost impl

end Foundations
