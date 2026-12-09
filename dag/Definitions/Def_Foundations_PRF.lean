import Definitions.Def_Foundations_Game

/-!
# Pseudo-random functions: secure, weakly secure and prefix-free secure PRFs

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 4.4: a pseudo-random
function (PRF) `F` defined over `(K, X, Y)` (Section 4.4.1, p. 132). Three primitives share
its algorithms:

* `PRF p`: well-formedness and **security** (Attack Game 4.2, p. 132–133, and Definition 4.2,
  p. 133);
* `WeakPRF p`: well-formedness and **weak security** (Definition 4.3, p. 133: the adversary sees
  `f` only at uniformly random points);
* `PrefixFreePRF p`: a PRF over `(K, X^{≤ℓ}, Y)`, well-formedness and **prefix-free security**
  (Definition 4.5, p. 152).

**Spaces.** `K = {0,1}^κ` (`keyLen`), `X = {0,1}^n` (`inLen`), `Y = {0,1}^m` (`outLen`); all are
parameters, since the attack games read them. The key is uniform (`k ←R K`), drawn by the
experiment. For `PrefixFreePRF`, inputs are sequences `(a₁, …, a_j)` of `j ≤ ℓ` blocks
`a_i ∈ {0,1}^n`; the sequence is given to `F` as the word `encodeTuple [a₁, …, a_j]`.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `F` | `k`, `x` | `y` | no |

`F` receives first the parameters `(1^λ, 1^κ, 1^n, 1^m)` (with `1^ℓ` appended for
`PrefixFreePRF`). It is deterministic ("a deterministic algorithm", Section 4.4.1).

**Propositions.**

1. `WellFormed`: for every `k ∈ K` and `x ∈ X`, `F(k, x) ∈ Y` (`F` maps `K × X` into `Y`).
2. `Secure` with `λ` bits (Attack Game 4.2): the adversary `A : Machine 1` queries `x ∈ X` on its
   only channel, adaptively, and receives `f(x)`, where `f = F(k, ·)` for `k ←R K` in
   Experiment `0` and `f ←R Funs[X, Y]` in Experiment `1`; queries outside `X` are answered with
   the empty word. For every adversary, `2^λ · PRFadv[A, F]² ≤ cost A`, where
   `PRFadv[A, F] = |Pr[W₀] − Pr[W₁]|`.
3. `WeaklySecure` with `λ` bits (Definition 4.3): as 2, but on each query (whatever its word) the
   challenger draws `x ←R X` and answers the pair `(x, f(x))` (the word `encodeTuple [x, f(x)]`).
4. `PrefixFreeSecure` with `λ` bits (Definition 4.5): as 2 for `F` over `(K, X^{≤ℓ}, Y)`, with
   queries non-empty sequences of at most `ℓ` blocks, no one of which is a proper prefix of
   another.

**Cost.** The steps of one run of `F` at its worst case (the machine's clock), plus its
description length.

**Parameter conditions.** With `outLen = 0` the output space has one element and every `F` is
secure; with `keyLen` small exhaustive key search wins. The instantiation takes `outLen ≥ 1` and a
key length of at least `λ` bits.

**Modelling choices.**

* Adversaries are explicit machines and "negligible advantage for every efficient adversary"
  becomes the concrete bound `cost / advantage² ≥ 2^λ` (see `Def_Foundations_Game`).
* The random function of Experiment `1` of Attack Games 4.2 and of Definition 4.3 is drawn up
  front, as in the book: `f` is uniform on the finite set `(Fin n → Bool) → (Fin m → Bool)`,
  which is `Funs[X, Y]` through the bijection `wordFun`/`funWord` between `{0,1}^n` and
  `Fin n → Bool` (`funWord_wordFun`, `wordFun_funWord`).
* For prefix-free security, the random function on `X^{≤ℓ}` is sampled lazily ("faithful gnome",
  Section 4.4.2, p. 133–134): a fresh query gets a fresh `y ←R Y`, a repeated query its earlier
  answer. This has the same law as an up-front `f ←R Funs[X^{≤ℓ}, Y]` and avoids building a finite
  type of block sequences. In Experiment `0` the same table is kept; since `F` is deterministic it
  changes nothing.
* Definition 4.5 restricts the class of adversaries to prefix-free ones. Here the challenger
  enforces the restriction instead: a query that is not a non-empty sequence of at most `ℓ`
  blocks, or that is a proper prefix of an earlier accepted query or has one as a proper prefix,
  is answered with the empty word and changes nothing. A prefix-free adversary never sees the
  difference, and any other adversary behaves as the prefix-free adversary that skips its
  forbidden queries; so this is the book's notion, except that the bookkeeping of prefix-freeness
  is not charged to the adversary (a slightly stronger requirement). Repeated identical queries
  are allowed, as in the book (a sequence is not a proper prefix of itself).
* Well-formedness (proposition 1) is the typing `F : K × X → Y` of the book.
-/

namespace Foundations

open SigabaNeo

namespace PRF

/-! ### Words of fixed length as functions -/

/-- The word `x` read as a function `Fin n → Bool` (bit `i` of `x`; missing bits read `false`). -/
def wordFun (n : ℕ) (x : List Bool) : Fin n → Bool := fun i => x.getD i false

/-- The word of the bits of `f`. -/
def funWord {n : ℕ} (f : Fin n → Bool) : List Bool := List.ofFn f

theorem funWord_length {n : ℕ} (f : Fin n → Bool) : (funWord f).length = n :=
  List.length_ofFn

/-- On words of `n` bits, `funWord ∘ wordFun n` is the identity. -/
theorem funWord_wordFun (x : List Bool) : funWord (wordFun x.length x) = x := by
  apply List.ext_getElem (by simp [funWord])
  intro i h₁ h₂
  simp [funWord, wordFun, List.getD_eq_getElem?_getD, h₂]

/-- `wordFun n ∘ funWord` is the identity. -/
theorem wordFun_funWord {n : ℕ} (f : Fin n → Bool) : wordFun n (funWord f) = f := by
  funext i
  simp [funWord, wordFun, List.getD_eq_getElem?_getD]

/-- The functions from `{0,1}^n` to `{0,1}^m`, as a finite type. -/
abbrev Funs (n m : ℕ) : Type := (Fin n → Bool) → (Fin m → Bool)

/-- The word function of `f ∈ Funs[{0,1}^n, {0,1}^m]`: `x ↦ f(x)`, as a deterministic law. -/
noncomputable def applyFun {n m : ℕ} (f : Funs n m) (x : List Bool) : PMF (List Bool) :=
  PMF.pure (funWord (f (wordFun n x)))

/-! ### The primitive -/

/-- The parameters of a PRF. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `κ`: keys are uniform in `{0,1}^κ`. -/
  keyLen : ℕ
  /-- `n`: inputs lie in `X = {0,1}^n`. -/
  inLen : ℕ
  /-- `m`: outputs lie in `Y = {0,1}^m`. -/
  outLen : ℕ

/-- The algorithms: `F` (`0`). -/
abbrev Alg := Fin 1

/-- `F`, the algorithm `0`. -/
def Alg.eval : Alg := 0

/-- The signature of `F`. -/
def sig (_ : Alg) : AlgSig :=
  { name := "F", inputs := ["k", "x"], outputs := ["y"], randomized := false }

/-- The encoded parameters given to `F`: `(1^λ, 1^κ, 1^n, 1^m)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, unary p.inLen, unary p.outLen]

/-- `F(k, x)` with the parameter word `pw`: the law of the output (a point mass). -/
noncomputable def evalWith (impl : Impl sig) (pw k x : List Bool) : PMF (List Bool) :=
  out1 impl Alg.eval pw [k, x]

/-- `F(k, x)`. -/
noncomputable def eval (p : Params) (impl : Impl sig) (k x : List Bool) : PMF (List Bool) :=
  evalWith impl (paramsWord p) k x

/-- Well-formedness: `F(k, x)` has `m` bits for every key of `κ` bits and input of `n` bits. -/
def WellFormed (p : Params) (impl : Impl sig) : Prop :=
  ∀ k x : List Bool, k.length = p.keyLen → x.length = p.inLen →
    ∀ y ∈ (eval p impl k x).support, y.length = p.outLen

/-! ### Security (Attack Game 4.2) -/

/-- The challenger answering queries `x ∈ X = {0,1}^n` with `f(x)`, for `f` given as a word
function `g`; other queries are answered with the empty word. -/
noncomputable def evalOracle (n : ℕ) (g : List Bool → PMF (List Bool)) :
    Fin 1 × List Bool → StateT Unit PMF (List Bool) := fun q s =>
  if q.2.length = n then (g q.2).map fun y => (y, s) else PMF.pure ([], s)

/-- The function of Experiment `0`: `f = F(k, ·)` for `k ←R K`. -/
noncomputable def realFun (p : Params) (impl : Impl sig) : PMF (List Bool → PMF (List Bool)) :=
  (uniformWord p.keyLen).map fun k => eval p impl k

/-- The function of Experiment `1`: `f ←R Funs[X, Y]`. -/
noncomputable def idealFun (p : Params) : PMF (List Bool → PMF (List Bool)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Funs p.inLen p.outLen)).map applyFun

/-- The experiment of Attack Game 4.2 with the function `f ← fLaw`: the adversary runs on
`(1^λ, 1^κ, 1^n, 1^m)` against the challenger answering `f`. -/
noncomputable def prfExp (p : Params) (fLaw : PMF (List Bool → PMF (List Bool))) (A : Machine 1) :
    PMF (List Bool × Unit) :=
  fLaw.bind fun g => A.runWith (evalOracle p.inLen g) (paramsWord p) ()

/-- Security with `λ` bits (Definition 4.2): every adversary has `cost / PRFadv² ≥ 2^λ`. -/
def Secure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (prfExp p (realFun p impl) A))
      (outputsOne (prfExp p (idealFun p) A))

/-! ### Weak security (Definition 4.3) -/

/-- The challenger of the weak game: on every query, `x ←R {0,1}^n` and the answer
`(x, f(x))`. -/
noncomputable def weakOracle (n : ℕ) (g : List Bool → PMF (List Bool)) :
    Fin 1 × List Bool → StateT Unit PMF (List Bool) := fun _ s =>
  (uniformWord n).bind fun x => (g x).map fun y => (encodeTuple [x, y], s)

/-- The experiment of the weak game with the function `f ← fLaw`. -/
noncomputable def weakExp (p : Params) (fLaw : PMF (List Bool → PMF (List Bool)))
    (A : Machine 1) : PMF (List Bool × Unit) :=
  fLaw.bind fun g => A.runWith (weakOracle p.inLen g) (paramsWord p) ()

/-- Weak security with `λ` bits (Definition 4.3): every adversary has
`cost / wPRFadv² ≥ 2^λ`. -/
def WeaklySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (weakExp p (realFun p impl) A))
      (outputsOne (weakExp p (idealFun p) A))

/-- The cost: one run of `F` at its worst-case steps, plus its description length. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.eval).time + (impl.machine Alg.eval).descLen

end PRF

/-! ### Prefix-free PRFs (Definition 4.5) -/

namespace PrefixFreePRF

/-- The parameters of a PRF over `(K, X^{≤ℓ}, Y)`. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `κ`: keys are uniform in `{0,1}^κ`. -/
  keyLen : ℕ
  /-- `n`: blocks lie in `X = {0,1}^n`. -/
  blockLen : ℕ
  /-- `m`: outputs lie in `Y = {0,1}^m`. -/
  outLen : ℕ
  /-- `ℓ`: inputs are sequences of at most `ℓ` blocks. -/
  maxBlocks : ℕ

/-- The encoded parameters given to `F`: `(1^λ, 1^κ, 1^n, 1^m, 1^ℓ)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, unary p.blockLen, unary p.outLen,
    unary p.maxBlocks]

/-- `xs ∈ X^{≤ℓ}`: at most `ℓ` blocks of `n` bits. -/
def IsInput (p : Params) (xs : List (List Bool)) : Prop :=
  xs.length ≤ p.maxBlocks ∧ ∀ a ∈ xs, a.length = p.blockLen

/-- `F(k, (a₁, …, a_j))`: `F` run on the word `encodeTuple [a₁, …, a_j]`. -/
noncomputable def eval (p : Params) (impl : Impl PRF.sig) (k : List Bool)
    (xs : List (List Bool)) : PMF (List Bool) :=
  PRF.evalWith impl (paramsWord p) k (encodeTuple xs)

/-- Well-formedness: `F(k, x) ∈ Y` for every key and every `x ∈ X^{≤ℓ}`. -/
def WellFormed (p : Params) (impl : Impl PRF.sig) : Prop :=
  ∀ (k : List Bool) (xs : List (List Bool)), k.length = p.keyLen → IsInput p xs →
    ∀ y ∈ (eval p impl k xs).support, y.length = p.outLen

/-- `xs` is a proper prefix of `ys`. -/
def ProperPrefix (xs ys : List (List Bool)) : Prop := xs <+: ys ∧ xs ≠ ys

/-- The encoding of block sequences, an embedding. -/
def tupleEmb : List (List Bool) ↪ List Bool := ⟨encodeTuple, encodeTuple_injective⟩

open Classical in
/-- The challenger of the prefix-free game, with fresh answers drawn from `g` (`F(k, ·)` in
Experiment `0`, a uniform `y ←R Y` in Experiment `1`). The state is the table of accepted queries
with their answers. A query is accepted if it encodes a non-empty sequence in `X^{≤ℓ}` that is not
a proper prefix of an accepted query and has none as a proper prefix; a repeated query gets its
recorded answer. Other queries are answered with the empty word and change nothing. -/
noncomputable def pfOracle (p : Params) (g : List (List Bool) → PMF (List Bool)) :
    Fin 1 × List Bool → StateT (List (List (List Bool) × List Bool)) PMF (List Bool) :=
  fun q st =>
    match decodeBy tupleEmb q.2 with
    | some xs =>
      if xs ≠ [] ∧ IsInput p xs ∧
          ∀ e ∈ st, ¬ ProperPrefix xs e.1 ∧ ¬ ProperPrefix e.1 xs then
        match st.find? (fun e => decide (e.1 = xs)) with
        | some e => PMF.pure (e.2, st)
        | none => (g xs).map fun y => (y, st ++ [(xs, y)])
      else PMF.pure ([], st)
    | none => PMF.pure ([], st)

/-- The experiment with fresh answers `g ← gLaw`. -/
noncomputable def pfExp (p : Params) (gLaw : PMF (List (List Bool) → PMF (List Bool)))
    (A : Machine 1) : PMF (List Bool × List (List (List Bool) × List Bool)) :=
  gLaw.bind fun g => A.runWith (pfOracle p g) (paramsWord p) []

/-- Experiment `0`: `k ←R K`, answers `F(k, ·)`. -/
noncomputable def realFun (p : Params) (impl : Impl PRF.sig) :
    PMF (List (List Bool) → PMF (List Bool)) :=
  (uniformWord p.keyLen).map fun k => eval p impl k

/-- Experiment `1`: fresh answers uniform in `Y` (a lazily sampled `f ←R Funs[X^{≤ℓ}, Y]`). -/
noncomputable def idealFun (p : Params) : PMF (List (List Bool) → PMF (List Bool)) :=
  PMF.pure fun _ => uniformWord p.outLen

/-- Prefix-free security with `λ` bits (Definition 4.5): every adversary has
`cost / PRFpfadv² ≥ 2^λ`. -/
def PrefixFreeSecure (p : Params) (impl : Impl PRF.sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (pfExp p (realFun p impl) A))
      (outputsOne (pfExp p (idealFun p) A))

end PrefixFreePRF

/-- A secure PRF at the parameters `p`: well-formedness (`0`) and security (`1`). -/
def PRF (p : PRF.Params) : Primitive where
  Params := PRF.Params
  params := p
  encodeParams := PRF.paramsWord
  Alg := PRF.Alg
  sig := PRF.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PRF.WellFormed p impl else PRF.Secure p impl
  cost _ impl := PRF.cost impl

/-- A weakly secure PRF at the parameters `p`: well-formedness (`0`) and weak security (`1`). -/
def WeakPRF (p : PRF.Params) : Primitive where
  Params := PRF.Params
  params := p
  encodeParams := PRF.paramsWord
  Alg := PRF.Alg
  sig := PRF.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PRF.WellFormed p impl else PRF.WeaklySecure p impl
  cost _ impl := PRF.cost impl

/-- A prefix-free secure PRF over `(K, X^{≤ℓ}, Y)` at the parameters `p`: well-formedness (`0`)
and prefix-free security (`1`). -/
def PrefixFreePRF (p : PrefixFreePRF.Params) : Primitive where
  Params := PrefixFreePRF.Params
  params := p
  encodeParams := PrefixFreePRF.paramsWord
  Alg := PRF.Alg
  sig := PRF.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then PrefixFreePRF.WellFormed p impl else PrefixFreePRF.PrefixFreeSecure p impl
  cost _ impl := PRF.cost impl

end Foundations
