import Definitions.Def_Foundations_Game

/-!
# Sigma protocols

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Sections 19.4–19.8 and 20.4.2:
a Sigma protocol `(P, V)` for an effective relation `R ⊆ X × Y` (Definitions 19.2 and 19.3,
p. 772) with challenge space `C`, and its properties:

* `SigmaProtocol R p`: completeness (Definition 19.3), **special soundness** (Definition 19.4, p. 773) and
  **special HVZK** (Definition 19.5, p. 774);
* `SigmaProtocolCHVZK R p`: completeness, special soundness and **special computational HVZK**
  (Attack Game 20.4 and Definition 20.6, p. 840);
* `SigmaProtocolWI R p`: completeness and **witness independence** (Attack Game 19.3 and Definition 19.8,
  p. 790);
* `OneWayKeyGen R p`: a key generation algorithm for `R` that is **one way** (Attack Game 19.2 and
  Definition 19.6, p. 783).

**Relations.** A `Relation` is the book's effective relation `R ⊆ X × Y` (Definition 19.2): the
witnesses `X` and statements `Y` with injective encodings as words, the relation `rel x y`
("`x` is a witness for `y`"), and the description given to the algorithms (the book's system
parameters, e.g. the group `G` and generator `g` of Schnorr's protocol, Example 19.1). It is fixed
outside the primitive, as in `Def_WE`. The language `L_R` (Definition 20.1, p. 823) is
`Relation.InL`. "Efficiently recognizable finite sets" is a property of the chosen relation and
is not needed by the propositions.

**Spaces.** The challenge space is `C = {0,1}^ℓ` (`chalLen`; a challenge space `{0, …, 2^ℓ − 1}`
inside `ℤ_q`, as for Schnorr, is this space under the binary encoding). Commitments `t`, prover
states and responses `z` are the implementation's words.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `P₁` | `x`, `y` | `t`, `st` | yes |
| `P₂` | `x`, `y`, `st`, `c` | `z` | yes |
| `V` | `y`, `t`, `c`, `z` | `b` | no |
| `Ext` | `y`, `t`, `c`, `z`, `c'`, `z'` | `x` | no |
| `Sim` | `y`, `c` | `t`, `z` | yes |

Each receives first the parameters `(1^λ, 1^ℓ, desc)`. The interactive prover `P(x, y)` is the pair
`P₁` (commitment, with the state `st` it keeps) and `P₂` (response). The verifier's only random
choice is the challenge `c ←R C` (Definition 19.3), which the experiments draw; its decision is the
deterministic `V(y, t, c, z)`, accepting when it outputs `[true]`. The witness extractor of special
soundness and the simulator of special HVZK exist "as efficient algorithms" in the book; here they
are algorithms of the implementation, so the cost counts them.

**Propositions.**

1. `Correct` (Definition 19.3): for every `(x, y) ∈ R` and every `c ∈ C`, the conversation of
   `P(x, y)` with challenge `c` is accepting with probability `1`.
2. `SpecialSound` (Definition 19.4): for every `y` and every two accepting conversations
   `(t, c, z)`, `(t, c', z')` for `y` with `c ≠ c'`, `Ext(y, t, c, z, c', z')` outputs (the
   encoding of) a witness for `y`.
3. `SpecialHVZK` (Definition 19.5): (i) for every `y ∈ Y` and `c ∈ C`, every output `(t, z)` of
   `Sim(y, c)` makes `(t, c, z)` accepting for `y`; (ii) for every `(x, y) ∈ R` and every
   `c ∈ C`, `Sim(y, c)` has the law of `(t, z)` in a conversation of `P(x, y)` with challenge `c`.
   Item (ii) is stated per challenge; since `c` is uniform on `C` and every challenge has positive
   mass, it is equivalent to the book's equality of the laws of `(t, c, z)`.
4. `SpecialCHVZK` with `λ` bits (Attack Game 20.4): item (i) above, and every adversary
   `A : Machine 1` that submits `(x, y)` (a word `encodeTuple [x, y]` with `(x, y) ∈ R`) and
   receives either a real conversation `(t, c, z)` (Experiment 0) or `c ←R C, (t, z) ← Sim(y, c)`
   (Experiment 1), as `encodeTuple [t, c, z]`, has `2^λ · cHVZKadv² ≤ cost A`. Only the first
   well-formed query is answered.
5. `WitnessIndependent` (Definition 19.8): for every adversary `A : Machine 2` (not necessarily
   efficient, as in the book), every `y` and every two witnesses `x, x'` for `y`, the output law of
   `A` given `y` and interacting concurrently with instances of `P(x, y)` equals that with
   `P(x', y)`. Channel `0` opens a prover instance `i` and answers `(i, t)` with `i` in unary;
   channel `1` takes `(i, c)` with `c ∈ C` and answers the response `z` of instance `i`, once.
   Equality of output laws is the book's `θ(x, y, s) = θ(x', y, s)` for every output `s`.
6. `KeyGenValid` and `OneWay` (key generation, p. 783): `G()` outputs `(pk, sk) = (y, x)` with
   `(x, y) ∈ R`; for every adversary `A : Machine` given `y` and outputting `x̂`,
   `2^λ · Pr[(x̂, y) ∈ R] ≤ cost A`. (The book's `sk = (x, y)` contains `y = pk`; only `x` is
   output.)

**Not modelled.** Soundness of Sigma protocols (Attack Game 20.1) and unpredictable commitments
(Definition 19.7) are not included.

**Parameter conditions.** With `chalLen = 0` the challenge space has one element, so special
soundness is vacuous (two distinct challenges never exist) and the trivial protocol (`V` accepts
everything) is a Sigma protocol for every relation. The knowledge error is `2^{−ℓ}`; uses of the
primitive need `chalLen ≥ 1`, in practice `chalLen` close to `λ`.

**Cost.** The steps of one run each of the algorithms at their worst case, plus the description
length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace SigmaProtocol

/-- An effective relation `R ⊆ X × Y` (Definition 19.2): witnesses and statements with their
encodings, the relation, and the description (system parameters) given to the algorithms. -/
structure Relation where
  /-- The witnesses `X`. -/
  X : Type
  /-- The statements `Y`. -/
  Y : Type
  /-- The encoding of witnesses. -/
  encX : X ↪ List Bool
  /-- The encoding of statements. -/
  encY : Y ↪ List Bool
  /-- `rel x y`: `x` is a witness for `y`. -/
  rel : X → Y → Prop
  /-- The description (system parameters) given to the algorithms. -/
  desc : List Bool

/-- The language `L_R` (Definition 20.1): the true statements. -/
def Relation.InL (R : Relation) (y : R.Y) : Prop := ∃ x, R.rel x y

/-- The word `w` encodes a witness for the statement `y`. -/
def Relation.IsWitWord (R : Relation) (w : List Bool) (y : R.Y) : Prop :=
  ∃ x, R.encX x = w ∧ R.rel x y

/-- The parameters of a Sigma protocol. -/
structure Params where
  /-- `λ`: the bits of security of special computational HVZK. -/
  secBits : ℕ
  /-- `ℓ`: the challenge space is `C = {0,1}^ℓ`. -/
  chalLen : ℕ

/-- The algorithms: `P₁` (`0`), `P₂` (`1`), `V` (`2`), `Ext` (`3`), `Sim` (`4`). -/
abbrev Alg := Fin 5

/-- `P₁`, the algorithm `0`. -/
def Alg.commit : Alg := 0

/-- `P₂`, the algorithm `1`. -/
def Alg.respond : Alg := 1

/-- `V`, the algorithm `2`. -/
def Alg.verify : Alg := 2

/-- `Ext`, the algorithm `3`. -/
def Alg.extract : Alg := 3

/-- `Sim`, the algorithm `4`. -/
def Alg.simulate : Alg := 4

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.commit then
    { name := "P1", inputs := ["x", "y"], outputs := ["t", "st"], randomized := true }
  else if a = Alg.respond then
    { name := "P2", inputs := ["x", "y", "st", "c"], outputs := ["z"], randomized := true }
  else if a = Alg.verify then
    { name := "V", inputs := ["y", "t", "c", "z"], outputs := ["b"], randomized := false }
  else if a = Alg.extract then
    { name := "Ext", inputs := ["y", "t", "c", "z", "c'", "z'"], outputs := ["x"],
      randomized := false }
  else
    { name := "Sim", inputs := ["y", "c"], outputs := ["t", "z"], randomized := true }

variable (R : Relation)

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, desc)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.chalLen, R.desc]

/-- `c` is a challenge: `c ∈ {0,1}^ℓ`. -/
def IsChal (p : Params) (c : List Bool) : Prop := c.length = p.chalLen

instance (p : Params) (c : List Bool) : Decidable (IsChal p c) :=
  inferInstanceAs (Decidable (c.length = p.chalLen))

section Algorithms

variable {R} (p : Params) (impl : Impl sig)

/-- `P₁(x, y)`: the law of the commitment and the prover's state. -/
noncomputable def commit (x : R.X) (y : R.Y) : PMF (List Bool × List Bool) :=
  out2 impl Alg.commit (paramsWord R p) [R.encX x, R.encY y]

/-- `P₂(x, y, st, c)`: the law of the response. -/
noncomputable def respond (x : R.X) (y : R.Y) (st c : List Bool) : PMF (List Bool) :=
  out1 impl Alg.respond (paramsWord R p) [R.encX x, R.encY y, st, c]

/-- `V(y, t, c, z)`: the law of the decision (a point mass: `V` is deterministic). -/
noncomputable def verify (y : R.Y) (t c z : List Bool) : PMF (List Bool) :=
  out1 impl Alg.verify (paramsWord R p) [R.encY y, t, c, z]

/-- `Ext(y, t, c, z, c', z')`: the law of the extracted witness (a point mass). -/
noncomputable def extract (y : R.Y) (t c z c' z' : List Bool) : PMF (List Bool) :=
  out1 impl Alg.extract (paramsWord R p) [R.encY y, t, c, z, c', z']

/-- `Sim(y, c)`: the law of the simulated commitment and response. -/
noncomputable def simulate (y : R.Y) (c : List Bool) : PMF (List Bool × List Bool) :=
  out2 impl Alg.simulate (paramsWord R p) [R.encY y, c]

/-- `(t, c, z)` is an accepting conversation for `y`: `V(y, t, c, z)` outputs `1`. -/
def Accepting (y : R.Y) (t c z : List Bool) : Prop :=
  verify p impl y t c z (encBit true) = 1

/-- The law of `(t, z)` in a conversation of `P(x, y)` with the challenge `c`. -/
noncomputable def honestGiven (x : R.X) (y : R.Y) (c : List Bool) :
    PMF (List Bool × List Bool) :=
  (commit p impl x y).bind fun ts => (respond p impl x y ts.2 c).map fun z => (ts.1, z)

/-- The law of the conversation `(t, c, z)` of `P(x, y)` with `V(y)`: `c ←R C`. -/
noncomputable def convLaw (x : R.X) (y : R.Y) : PMF (List Bool × List Bool × List Bool) :=
  (uniformWord p.chalLen).bind fun c => (honestGiven p impl x y c).map fun tz => (tz.1, c, tz.2)

/-- The law of a simulated conversation: `c ←R C, (t, z) ← Sim(y, c)`. -/
noncomputable def simConvLaw (y : R.Y) : PMF (List Bool × List Bool × List Bool) :=
  (uniformWord p.chalLen).bind fun c => (simulate p impl y c).map fun tz => (tz.1, c, tz.2)

end Algorithms

/-! ### Completeness, special soundness, special HVZK -/

/-- Completeness (Definition 19.3): for every `(x, y) ∈ R` and challenge `c`, every conversation
of `P(x, y)` with challenge `c` is accepting. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ c, IsChal p c →
    ∀ tz ∈ (honestGiven p impl x y c).support, Accepting p impl y tz.1 c tz.2

/-- Special soundness (Definition 19.4): from two accepting conversations with the same
commitment and different challenges, `Ext` always outputs a witness. -/
def SpecialSound (p : Params) (impl : Impl sig) : Prop :=
  ∀ (y : R.Y) (t c z c' z' : List Bool), IsChal p c → IsChal p c' → c ≠ c' →
    Accepting p impl y t c z → Accepting p impl y t c' z' →
    ∀ w ∈ (extract p impl y t c z c' z').support, R.IsWitWord w y

/-- Item (i) of Definition 19.5 (and of the simulators of Section 20.4.2): `Sim(y, c)` always
outputs an accepting conversation, for every statement (true or false). -/
def SimAccepting (p : Params) (impl : Impl sig) : Prop :=
  ∀ (y : R.Y) (c : List Bool), IsChal p c →
    ∀ tz ∈ (simulate p impl y c).support, Accepting p impl y tz.1 c tz.2

/-- Special HVZK (Definition 19.5): the simulator's output is always accepting, and for every
`(x, y) ∈ R` and challenge `c` it has the law of the real `(t, z)` given `c`. -/
def SpecialHVZK (p : Params) (impl : Impl sig) : Prop :=
  SimAccepting R p impl ∧
    ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ c, IsChal p c →
      simulate p impl y c = honestGiven p impl x y c

/-! ### Special computational HVZK (Attack Game 20.4) -/

open Classical in
/-- The challenger of Experiment `b` of Attack Game 20.4: the first query `(x, y)` with
`(x, y) ∈ R` is answered with a real (`b = false`) or simulated (`b = true`) conversation
`encodeTuple [t, c, z]`; the state records whether it was answered. -/
noncomputable def chvzkOracle (p : Params) (impl : Impl sig) (b : Bool) :
    Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun q done =>
  if done then PMF.pure ([], done) else
    match decodeArgs 2 q.2 with
    | some [xw, yw] =>
      match decodeBy R.encX xw, decodeBy R.encY yw with
      | some x, some y =>
        if R.rel x y then
          (if b then simConvLaw p impl y else convLaw p impl x y).map
            fun tcz => (encodeTuple [tcz.1, tcz.2.1, tcz.2.2], true)
        else PMF.pure ([], done)
      | _, _ => PMF.pure ([], done)
    | _ => PMF.pure ([], done)

/-- Experiment `b` of Attack Game 20.4. -/
noncomputable def chvzkExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 1) :
    PMF (List Bool × Bool) :=
  A.runWith (chvzkOracle R p impl b) (paramsWord R p) false

/-- Special computational HVZK with `λ` bits (Definition 20.6): the simulator always outputs
accepting conversations, and every adversary has `cost / cHVZKadv² ≥ 2^λ`. -/
def SpecialCHVZK (p : Params) (impl : Impl sig) : Prop :=
  SimAccepting R p impl ∧
    ∀ A : Machine 1,
      IndistBits p.secBits A.cost (outputsOne (chvzkExp R p impl false A))
        (outputsOne (chvzkExp R p impl true A))

/-! ### Witness independence (Attack Game 19.3) -/

/-- The challenger of Experiment `(x, y)` of Attack Game 19.3. The state lists the prover
instances: the state `st` of an instance awaiting its challenge, `none` once it has responded.
Channel `0` opens an instance and answers `(i, t)`; channel `1` takes `(i, c)` and answers `z`. -/
noncomputable def wiOracle (p : Params) (impl : Impl sig) (x : R.X) (y : R.Y) :
    Fin 2 × List Bool → StateT (List (Option (List Bool))) PMF (List Bool) := fun q ss =>
  if q.1 = 0 then
    (commit p impl x y).map fun ts =>
      (encodeTuple [unary ss.length, ts.1], ss ++ [some ts.2])
  else
    match decodeArgs 2 q.2 with
    | some [iw, c] =>
      match ss.getD iw.length none with
      | some st =>
        if iw = unary iw.length ∧ IsChal p c then
          (respond p impl x y st c).map fun z => (z, ss.set iw.length none)
        else PMF.pure ([], ss)
      | none => PMF.pure ([], ss)
    | _ => PMF.pure ([], ss)

/-- The law of the adversary's output in Experiment `(x, y)`: it is given `y`. -/
noncomputable def wiOutput (p : Params) (impl : Impl sig) (A : Machine 2) (x : R.X) (y : R.Y) :
    PMF (List Bool) :=
  (A.runWith (wiOracle R p impl x y) (encodeTuple [paramsWord R p, R.encY y]) []).map Prod.fst

/-- Witness independence (Definition 19.8): for every adversary, the law of its output does not
depend on which witness for `y` the provers use. -/
def WitnessIndependent (p : Params) (impl : Impl sig) : Prop :=
  ∀ (A : Machine 2) (y : R.Y) (x x' : R.X), R.rel x y → R.rel x' y →
    wiOutput R p impl A x y = wiOutput R p impl A x' y

/-- The cost: one run each of `P₁`, `P₂`, `V`, `Ext` and `Sim` at their worst-case steps, plus
the description length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  ∑ a : Alg, ((impl.machine a).time + (impl.machine a).descLen)

end SigmaProtocol

/-! ### One-way key generation (Attack Game 19.2) -/

namespace OneWayKeyGen

/-- The parameters of a key generation algorithm for `R`. -/
structure Params where
  /-- `λ`: the bits of security of one-wayness. -/
  secBits : ℕ

/-- The only algorithm: `G` (`0`). -/
abbrev Alg := Fin 1

/-- `G`, the algorithm `0`. -/
def Alg.gen : Alg := 0

/-- The signature of `G`: it takes no input and outputs `pk = y` and the witness `x` of
`sk = (x, y)`. -/
def sig (_ : Alg) : AlgSig :=
  { name := "G", inputs := [], outputs := ["y", "x"], randomized := true }

variable (R : SigmaProtocol.Relation)

/-- The encoded parameters given to `G`: `(1^λ, desc)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, R.desc]

/-- `G()`: the law of `(y, x)`. -/
noncomputable def gen (p : Params) (impl : Impl sig) : PMF (List Bool × List Bool) :=
  out2 impl Alg.gen (paramsWord R p) []

/-- The pair of words `(y, x)` encodes a statement and a witness for it. -/
def InR (yw xw : List Bool) : Prop := ∃ y : R.Y, R.encY y = yw ∧ R.IsWitWord xw y

/-- `G` is a key generation algorithm for `R`: it always outputs `(y, x)` with `(x, y) ∈ R`. -/
def KeyGenValid (p : Params) (impl : Impl sig) : Prop :=
  ∀ yx ∈ (gen R p impl).support, InR R yx.1 yx.2

/-- Attack Game 19.2: `(y, x) ← G()`, the adversary is given `y` and outputs `x̂`; the result is
`(y, x̂)`. -/
noncomputable def owExp (p : Params) (impl : Impl sig) (A : Machine) :
    PMF (List Bool × List Bool) :=
  (gen R p impl).bind fun yx =>
    (A.run (encodeTuple [paramsWord R p, yx.1])).map fun xh => (yx.1, xh)

/-- One-wayness with `λ` bits (Definition 19.6): every adversary has
`cost / OWadv ≥ 2^λ`, where `OWadv` is the probability that `(x̂, y) ∈ R`. -/
def OneWay (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (prob (owExp R p impl A) fun r => InR R r.1 r.2)

/-- The cost: one run of `G` at its worst-case steps, plus its description length. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.gen).time + (impl.machine Alg.gen).descLen

end OneWayKeyGen

/-- A Sigma protocol for `R` at the parameters `p` (Definitions 19.3–19.5): completeness (`0`),
special soundness (`1`) and special HVZK (`2`). -/
def SigmaProtocol (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) : Primitive where
  Params := SigmaProtocol.Params
  params := p
  encodeParams := SigmaProtocol.paramsWord R
  Alg := SigmaProtocol.Alg
  sig := SigmaProtocol.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then SigmaProtocol.Correct R p impl
    else if i = 1 then SigmaProtocol.SpecialSound R p impl
    else SigmaProtocol.SpecialHVZK R p impl
  cost _ impl := SigmaProtocol.cost impl

/-- A special computational HVZK Sigma protocol for `R` at the parameters `p` (Definition 20.6):
completeness (`0`), special soundness (`1`) and special cHVZK with `λ` bits (`2`). -/
def SigmaProtocolCHVZK (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) : Primitive where
  Params := SigmaProtocol.Params
  params := p
  encodeParams := SigmaProtocol.paramsWord R
  Alg := SigmaProtocol.Alg
  sig := SigmaProtocol.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then SigmaProtocol.Correct R p impl
    else if i = 1 then SigmaProtocol.SpecialSound R p impl
    else SigmaProtocol.SpecialCHVZK R p impl
  cost _ impl := SigmaProtocol.cost impl

/-- A witness-independent Sigma protocol for `R` at the parameters `p` (Definition 19.8):
completeness (`0`) and witness independence (`1`). -/
def SigmaProtocolWI (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) : Primitive where
  Params := SigmaProtocol.Params
  params := p
  encodeParams := SigmaProtocol.paramsWord R
  Alg := SigmaProtocol.Alg
  sig := SigmaProtocol.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then SigmaProtocol.Correct R p impl else SigmaProtocol.WitnessIndependent R p impl
  cost _ impl := SigmaProtocol.cost impl

/-- A one-way key generation algorithm for `R` at the parameters `p` (Definition 19.6): validity
(`0`, its outputs are in `R`) and one-wayness with `λ` bits (`1`). -/
def OneWayKeyGen (R : SigmaProtocol.Relation) (p : OneWayKeyGen.Params) : Primitive where
  Params := OneWayKeyGen.Params
  params := p
  encodeParams := OneWayKeyGen.paramsWord R
  Alg := OneWayKeyGen.Alg
  sig := OneWayKeyGen.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then OneWayKeyGen.KeyGenValid R p impl else OneWayKeyGen.OneWay R p impl
  cost _ impl := OneWayKeyGen.cost impl

end Foundations
