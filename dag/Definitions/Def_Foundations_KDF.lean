import Definitions.Def_Foundations_Game

/-!
# Secure key derivation functions and functions one-way on `d` iterates

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6). Two primitives on a single
deterministic function:

* `KDF p`: a **secure KDF** `F : X × Y → Z` (Attack Game 11.3 and Definition 11.5, pp. 448–449),
  the standard-model assumption on the hash function of ElGamal (Section 11.5.2). It needs no
  random oracle.
* `IterOneWay p`: a function `f : X → X` that is **one-way on `d` iterates** (Attack Game 14.1 and
  Definition 14.5, p. 591), the assumption of the Winternitz signature scheme (Section 14.3).

## Secure KDF

**Spaces.** `X` and `Y` are arbitrary nonempty finite sets of words (`xSet`, `ySet`), as in the
book ("`X`, `Y`, and `Z` are arbitrary, finite sets"), each sampled uniformly by the challenger:
for ElGamal (Theorem 11.5, `H : G² → K`) both are the set of encodings of the group `G`, which is
usually a sparse subset of the words of some length — security on uniform bit strings would say
nothing about uniform group elements. `Z = {0,1}^{nz}` (`zLen`): the derived value is a symmetric
key, and every symmetric-key primitive of this collection has key space `{0,1}^ℓ`.

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `F` | `x`, `y` | `z` | no |

`F` receives first `(1^λ, 1^{nz})`. The sets `X`, `Y` are not encoded into the parameters (they
may have exponentially many elements); `F` and the adversary know them as part of the scheme, as
in the book, where they are fixed by the instantiation.

**Propositions.**

1. `WellDefined`: `F(x, y) ∈ Z` for every `x ∈ X`, `y ∈ Y`.
2. `SecureKDF` with `λ` bits (Attack Game 11.3): in Experiment `b` the challenger draws
   `x ←R X`, `y ←R Y` (exactly uniform on the finite sets: the challenger is not a clocked
   machine), sets `z₀ ← F(x, y)`, `z₁ ←R Z`, and the adversary `A : Machine` runs on
   `encodeTuple [(1^λ, 1^{nz}), x, z_b]` and outputs a bit. For every adversary,
   `2^λ · KDFadv[A, F]² ≤ cost A`.

**Parameter conditions.** The notion is meaningful only when `Y` carries more than `nz` bits of
min-entropy (`|Y| > 2^{nz}` at the least); with `zLen = 0` or `|Y| ≤ 2^{nz}` small it is trivial or
unsatisfiable, and the instantiation must choose the sets accordingly.

**Cost.** The worst-case steps of `F` plus its description length.

## One-way on `d` iterates

**Spaces.** `X = {0,1}^n` (`len`), the case `f : {0,1}^n → {0,1}^n`; `d ≥ 1`
(`iters`); `f^{(j)}` is the `j`-fold composition.

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `f` | `x` | `f(x)` | no |

`f` receives first `(1^λ, 1^n, 1^d)`.

**Propositions.**

1. `WellDefined`: `f(x) ∈ X` for every `x ∈ X`.
2. `OneWayOnIterates` with `λ` bits (Attack Game 14.1): the adversary `A : Machine 1` sends `1^j`
   with `1 ≤ j ≤ d` on its channel; the challenger draws `x ←R X` and answers `y ← f^{(j)}(x)`
   (later and malformed queries are answered with the empty word); `A` outputs `x'`. It wins if
   `x' ∈ X` and `f(x') = y`. For every adversary, `2^λ · iOWadv[A, f, d] ≤ cost A`.

**Cost.** The worst-case steps of `f` plus its description length. (A use of the function in
Winternitz runs it up to `d` times per chain; the cost counts one run, as for the other hash
functions.)

**Parameter conditions.** With `d = 0` there is no valid index, every adversary loses and the
notion is vacuous; with `n` small (`2^n ≤ 2^λ`-ish) exhaustive search wins. The instantiation must
take `d ≥ 1` and `n` large.

**Modelling choices.** `X = {0,1}^n` is a fixed-length space (the book allows an arbitrary
finite `X`; Winternitz uses bit strings); the index `j` is sent in unary; the inverse `x'` must
lie in `X` (the book's adversary outputs `x' ∈ X`). An adversary that sends no well-formed `j`
loses. Both functions are keyless: a distinguishing game (KDF, with `x`, `y` uniform on the
given sets) or an inversion game on fresh
randomness (`x ←R X`) has no fixed solution a machine could hard-wire.
-/

namespace Foundations

open SigabaNeo

namespace KDF

/-- The parameters of a key derivation function `F : X × Y → Z`. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `X`: a nonempty finite set of words (e.g. the encodings of a group `G`). -/
  xSet : Finset (List Bool)
  /-- `Y`: a nonempty finite set of words. -/
  ySet : Finset (List Bool)
  /-- `X` is nonempty. -/
  xSet_nonempty : xSet.Nonempty
  /-- `Y` is nonempty. -/
  ySet_nonempty : ySet.Nonempty
  /-- `Z = {0,1}^{zLen}`. -/
  zLen : ℕ

/-- The only algorithm: `F` (`0`). -/
abbrev Alg := Fin 1

/-- `F`, algorithm `0`. -/
def Alg.eval : Alg := 0

/-- The signature of the algorithm. -/
def sig (_ : Alg) : AlgSig :=
  { name := "F", inputs := ["x", "y"], outputs := ["z"], randomized := false }

/-- The encoded parameters given to `F`: `(1^λ, 1^{nz})`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.zLen]

/-- `x ←R X`: the uniform law on `X`. -/
noncomputable def uniformX (p : Params) : PMF (List Bool) :=
  Cslib.Probability.PMF.uniformOfFinset p.xSet p.xSet_nonempty

/-- `y ←R Y`: the uniform law on `Y`. -/
noncomputable def uniformY (p : Params) : PMF (List Bool) :=
  Cslib.Probability.PMF.uniformOfFinset p.ySet p.ySet_nonempty

/-- `F(x, y)`: the law of its output (a point mass: `F` is deterministic). -/
noncomputable def eval (p : Params) (impl : Impl sig) (x y : List Bool) : PMF (List Bool) :=
  out1 impl Alg.eval (paramsWord p) [x, y]

/-- `F` maps `X × Y` into `Z`. -/
def WellDefined (p : Params) (impl : Impl sig) : Prop :=
  ∀ x ∈ p.xSet, ∀ y ∈ p.ySet,
    prob (eval p impl x y) (fun z => z.length = p.zLen) = 1

/-- The challenge `(x, z_b)` of Experiment `b` of Attack Game 11.3, encoded with the parameters:
`x ←R X`, `y ←R Y`, `z₀ ← F(x, y)`, `z₁ ←R Z`. -/
noncomputable def challenge (p : Params) (impl : Impl sig) (b : Bool) : PMF (List Bool) :=
  (uniformX p).bind fun x =>
    (uniformY p).bind fun y =>
      (if b then uniformWord p.zLen else eval p impl x y).map fun z =>
        encodeTuple [paramsWord p, x, z]

/-- The probability that `A` outputs `1` in Experiment `b`. -/
noncomputable def kdfProb (p : Params) (impl : Impl sig) (b : Bool) (A : Machine) : ℝ :=
  prob ((challenge p impl b).bind A.run) fun out => out = [true]

/-- Secure KDF with `λ` bits (Definition 11.5): every adversary has `cost / KDFadv² ≥ 2^λ`. -/
def SecureKDF (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, IndistBits p.secBits A.cost (kdfProb p impl false A) (kdfProb p impl true A)

/-- The cost: one run of `F` at its worst-case steps, plus its description length. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.eval).time + (impl.machine Alg.eval).descLen

end KDF

/-- A secure key derivation function at the parameters `p` (Definition 11.5): well-definedness
(`0`) and security (`1`). -/
def KDF (p : KDF.Params) : Primitive where
  Params := KDF.Params
  params := p
  encodeParams := KDF.paramsWord
  Alg := KDF.Alg
  sig := KDF.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then KDF.WellDefined p impl else KDF.SecureKDF p impl
  cost _ impl := KDF.cost impl

namespace IterOneWay

/-- The parameters of a function `f : {0,1}^n → {0,1}^n` one-way on `d` iterates. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `n`: `X = {0,1}^n`. -/
  len : ℕ
  /-- `d`: the number of iterates. -/
  iters : ℕ

/-- The only algorithm: `f` (`0`). -/
abbrev Alg := Fin 1

/-- `f`, algorithm `0`. -/
def Alg.eval : Alg := 0

/-- The signature of the algorithm. -/
def sig (_ : Alg) : AlgSig :=
  { name := "f", inputs := ["x"], outputs := ["y"], randomized := false }

/-- The encoded parameters given to `f`: `(1^λ, 1^n, 1^d)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.len, unary p.iters]

/-- `f(x)`: the law of its output (a point mass: `f` is deterministic). -/
noncomputable def eval (p : Params) (impl : Impl sig) (x : List Bool) : PMF (List Bool) :=
  out1 impl Alg.eval (paramsWord p) [x]

/-- `f^{(j)}(x)`: the law of the `j`-fold iterate. -/
noncomputable def iter (p : Params) (impl : Impl sig) : ℕ → List Bool → PMF (List Bool)
  | 0, x => PMF.pure x
  | j + 1, x => (iter p impl j x).bind (eval p impl)

/-- Sanity check of the iterate convention: `f^{(1)} = f`. -/
theorem iter_one (p : Params) (impl : Impl sig) (x : List Bool) :
    iter p impl 1 x = eval p impl x := by
  simp [iter]

/-- `f` maps `X` into `X`. -/
def WellDefined (p : Params) (impl : Impl sig) : Prop :=
  ∀ x : List Bool, x.length = p.len → prob (eval p impl x) (fun y => y.length = p.len) = 1

/-- `w` is the index word `1^j` with `1 ≤ j ≤ d`. -/
def IsIndex (p : Params) (w : List Bool) : Prop :=
  w = unary w.length ∧ 1 ≤ w.length ∧ w.length ≤ p.iters

instance (p : Params) (w : List Bool) : Decidable (IsIndex p w) :=
  inferInstanceAs (Decidable (w = unary w.length ∧ 1 ≤ w.length ∧ w.length ≤ p.iters))

/-- The challenger of Attack Game 14.1: the first query `1^j` with `1 ≤ j ≤ d` is answered with
`y ← f^{(j)}(x)` for `x ←R X`; the state records `y`. Later and malformed queries get the empty
word. -/
noncomputable def iowOracle (p : Params) (impl : Impl sig) :
    Fin 1 × List Bool → StateT (Option (List Bool)) PMF (List Bool) := fun q st =>
  match st with
  | some _ => PMF.pure ([], st)
  | none =>
    if IsIndex p q.2 then
      ((uniformWord p.len).bind fun x => iter p impl q.2.length x).map fun y => (y, some y)
    else PMF.pure ([], st)

/-- The experiment of Attack Game 14.1; the result is whether the adversary's output `x' ∈ X`
satisfies `f(x') = y`. -/
noncomputable def iowExp (p : Params) (impl : Impl sig) (A : Machine 1) : PMF Bool :=
  (A.runWith (iowOracle p impl) (paramsWord p) none).bind fun r =>
    match r.2 with
    | none => PMF.pure false
    | some y =>
      if r.1.length = p.len then (eval p impl r.1).map fun fx => decide (fx = y)
      else PMF.pure false

/-- One-way on `d` iterates with `λ` bits (Definition 14.5): every adversary has
`cost / iOWadv ≥ 2^λ`. -/
def OneWayOnIterates (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (iowExp p impl A) fun w => w = true)

/-- The cost: one run of `f` at its worst-case steps, plus its description length. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.eval).time + (impl.machine Alg.eval).descLen

end IterOneWay

/-- A function `{0,1}^n → {0,1}^n` one-way on `d` iterates at the parameters `p`
(Definition 14.5): well-definedness (`0`) and one-wayness on iterates (`1`). -/
def IterOneWay (p : IterOneWay.Params) : Primitive where
  Params := IterOneWay.Params
  params := p
  encodeParams := IterOneWay.paramsWord
  Alg := IterOneWay.Alg
  sig := IterOneWay.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then IterOneWay.WellDefined p impl
    -- at `d = 0` no challenge exists (Game 14.1 needs `1 ≤ j ≤ d`): the claim requires `d ≥ 1`
    else 1 ≤ p.iters ∧ IterOneWay.OneWayOnIterates p impl
  cost _ impl := IterOneWay.cost impl

end Foundations
