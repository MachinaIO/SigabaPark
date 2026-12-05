import Definitions.Def_Foundations_PRF

/-!
# Block ciphers: security and strong security

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 4.1: a block cipher
`E = (E, D)` defined over `(K, X)`, a deterministic cipher whose message and ciphertext spaces are
the same finite set `X` of data blocks (p. 96). Two primitives share its algorithms:

* `BlockCipher p`: correctness and **security** (Attack Game 4.1, p. 97–98, and Definition 4.1,
  p. 98);
* `StrongBlockCipher p`: correctness and **strong security** (Section 4.1.3, p. 101–102: the
  adversary also makes inverse queries, answered with `D` in Experiment `0`).

**Spaces.** `K = {0,1}^κ` (`keyLen`) and `X = {0,1}^n` (`blockLen`), both parameters. The key is
uniform (`k ←R K`), drawn by the experiment.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `E` | `k`, `x` | `y` | no |
| `D` | `k`, `y` | `x` | no |

Each receives first the parameters `(1^λ, 1^κ, 1^n)`. Both are deterministic (a block cipher is a
deterministic cipher).

**Propositions.**

1. `Correct`: for every `k ∈ K` and `x ∈ X`, `E(k, x) ∈ X` and `D(k, E(k, x)) = x` (the
   correctness of a cipher, Section 2.1.1, with ciphertext space `X`). Then `E(k, ·)` is a
   permutation of `X` and `D(k, ·)` its inverse on `X` (p. 96).
2. `Secure` with `λ` bits (Attack Game 4.1): the adversary `A : Machine 1` queries data blocks
   `x ∈ X` adaptively and receives `f(x)`, where `f = E(k, ·)` for `k ←R K` in Experiment `0` and
   `f ←R Perms[X]` in Experiment `1`; queries outside `X` are answered with the empty word. For
   every adversary, `2^λ · BCadv[A, E]² ≤ cost A`, where `BCadv[A, E] = |Pr[W₀] − Pr[W₁]|`.
3. `StronglySecure` with `λ` bits (Section 4.1.3): `A : Machine 2` makes forward queries
   `x ∈ X` on channel `0`, answered with `f(x)`, and inverse queries `y ∈ X` on channel `1`,
   answered with `f⁻¹(y)`, computed with `D(k, ·)` in Experiment `0`. Same bound.

**Cost.** The steps of one run each of `E` and `D` at their worst case (the machines' clocks), plus
the description length of each machine.

**Parameter conditions.** With `blockLen = 0` the block space has one element and every cipher is
secure; with `keyLen` small exhaustive key search wins. The instantiation takes `blockLen ≥ 1`
(in practice large enough that the PRF switching term is small) and `keyLen ≥ λ`.

**Modelling choices.**

* Adversaries are explicit machines and "negligible advantage for every efficient adversary"
  becomes the concrete bound `cost / advantage² ≥ 2^λ` (see `Def_Foundations_Game`).
* The random permutation of Experiment `1` is drawn up front, as in Attack Game 4.1: it is uniform
  on the finite group `Equiv.Perm (Fin n → Bool)`, which is `Perms[X]` through the bijection
  `PRF.wordFun`/`PRF.funWord` between `{0,1}^n` and `Fin n → Bool` (the lazy "faithful gnome" of
  Section 4.1.2 has the same law).
* The book leaves the strong game to the reader (Exercise 4.9); it is the game of Section 4.1.3
  with the same advantage `|Pr[W₀] − Pr[W₁]|`. Queries outside `X` are answered with the empty
  word on both channels.
* Correctness includes `E(k, x) ∈ X` (the ciphertext space of a block cipher is `X`).
-/

namespace Foundations

open SigabaNeo

namespace BlockCipher

/-- The parameters of a block cipher. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `κ`: keys are uniform in `{0,1}^κ`. -/
  keyLen : ℕ
  /-- `n`: data blocks lie in `X = {0,1}^n`. -/
  blockLen : ℕ

/-- The algorithms: `E` (`0`) and `D` (`1`). -/
abbrev Alg := Fin 2

/-- `E`, the algorithm `0`. -/
def Alg.enc : Alg := 0

/-- `D`, the algorithm `1`. -/
def Alg.dec : Alg := 1

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.enc then
    { name := "E", inputs := ["k", "x"], outputs := ["y"], randomized := false }
  else
    { name := "D", inputs := ["k", "y"], outputs := ["x"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^κ, 1^n)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, unary p.blockLen]

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `E(k, x)`: the law of its output (a point mass). -/
noncomputable def enc (k x : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [k, x]

/-- `D(k, y)`: the law of its output (a point mass). -/
noncomputable def dec (k y : List Bool) : PMF (List Bool) :=
  out1 impl Alg.dec (paramsWord p) [k, y]

/-- The law of `D(k, E(k, x))`. -/
noncomputable def decryptLaw (k x : List Bool) : PMF (List Bool) :=
  (enc p impl k x).bind (dec p impl k)

end Algorithms

/-- Correctness: for every key and data block, `E(k, x)` is a data block and
`D(k, E(k, x)) = x`, with probability `1`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ k x : List Bool, k.length = p.keyLen → x.length = p.blockLen →
    (∀ y ∈ (enc p impl k x).support, y.length = p.blockLen) ∧ decryptLaw p impl k x x = 1

/-! ### The permutations of Experiment `1` -/

/-- The permutations of `{0,1}^n`, as a finite group. -/
abbrev Perms (n : ℕ) : Type := Equiv.Perm (Fin n → Bool)

/-- `x ↦ σ(x)` on words, as a deterministic law. -/
noncomputable def applyPerm {n : ℕ} (σ : Perms n) (x : List Bool) : PMF (List Bool) :=
  PMF.pure (PRF.funWord (σ (PRF.wordFun n x)))

/-- `y ↦ σ⁻¹(y)` on words, as a deterministic law. -/
noncomputable def applyPermInv {n : ℕ} (σ : Perms n) (y : List Bool) : PMF (List Bool) :=
  PMF.pure (PRF.funWord (σ.symm (PRF.wordFun n y)))

/-! ### Security (Attack Game 4.1) -/

/-- Experiment `0`: `f = E(k, ·)` for `k ←R K`. -/
noncomputable def realPerm (p : Params) (impl : Impl sig) : PMF (List Bool → PMF (List Bool)) :=
  (uniformWord p.keyLen).map fun k => enc p impl k

/-- Experiment `1`: `f ←R Perms[X]`. -/
noncomputable def idealPerm (p : Params) : PMF (List Bool → PMF (List Bool)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Perms p.blockLen)).map applyPerm

/-- The experiment of Attack Game 4.1 with `f ← fLaw`: the adversary runs on `(1^λ, 1^κ, 1^n)`
against the challenger answering `x ∈ X` with `f(x)`. -/
noncomputable def bcExp (p : Params) (fLaw : PMF (List Bool → PMF (List Bool))) (A : Machine 1) :
    PMF (List Bool × Unit) :=
  fLaw.bind fun f => A.runWith (PRF.evalOracle p.blockLen f) (paramsWord p) ()

/-- Security with `λ` bits (Definition 4.1): every adversary has `cost / BCadv² ≥ 2^λ`. -/
def Secure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (bcExp p (realPerm p impl) A))
      (outputsOne (bcExp p (idealPerm p) A))

/-! ### Strong security (Section 4.1.3) -/

/-- The challenger of the strong game, with `f` and `f⁻¹` given as word functions: a forward
query `x ∈ X` (channel `0`) is answered with `f(x)`, an inverse query `y ∈ X` (channel `1`) with
`f⁻¹(y)`; other queries with the empty word. -/
noncomputable def strongOracle (n : ℕ)
    (fs : (List Bool → PMF (List Bool)) × (List Bool → PMF (List Bool))) :
    Fin 2 × List Bool → StateT Unit PMF (List Bool) := fun q s =>
  if q.2.length = n then
    ((if q.1 = 0 then fs.1 else fs.2) q.2).map fun y => (y, s)
  else PMF.pure ([], s)

/-- Experiment `0`: `(f, f⁻¹) = (E(k, ·), D(k, ·))` for `k ←R K`. -/
noncomputable def realPair (p : Params) (impl : Impl sig) :
    PMF ((List Bool → PMF (List Bool)) × (List Bool → PMF (List Bool))) :=
  (uniformWord p.keyLen).map fun k => (enc p impl k, dec p impl k)

/-- Experiment `1`: `f ←R Perms[X]` with its inverse. -/
noncomputable def idealPair (p : Params) :
    PMF ((List Bool → PMF (List Bool)) × (List Bool → PMF (List Bool))) :=
  (Cslib.Probability.PMF.uniformOfFintype (Perms p.blockLen)).map fun σ =>
    (applyPerm σ, applyPermInv σ)

/-- The experiment of the strong game with `(f, f⁻¹) ← fsLaw`. -/
noncomputable def strongExp (p : Params)
    (fsLaw : PMF ((List Bool → PMF (List Bool)) × (List Bool → PMF (List Bool))))
    (A : Machine 2) : PMF (List Bool × Unit) :=
  fsLaw.bind fun fs => A.runWith (strongOracle p.blockLen fs) (paramsWord p) ()

/-- Strong security with `λ` bits (Section 4.1.3): every adversary with forward and inverse
queries has `cost / advantage² ≥ 2^λ`. -/
def StronglySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2,
    IndistBits p.secBits A.cost (outputsOne (strongExp p (realPair p impl) A))
      (outputsOne (strongExp p (idealPair p) A))

/-- The cost: one run each of `E` and `D` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.enc).time + (impl.machine Alg.dec).time +
    ((impl.machine Alg.enc).descLen + (impl.machine Alg.dec).descLen)

/-! ### Sanity -/

/-- In Experiment `1`, the inverse oracle undoes the forward oracle on `X`. -/
theorem applyPermInv_applyPerm {n : ℕ} (σ : Perms n) (x : List Bool) (hx : x.length = n) :
    (applyPerm σ x).bind (applyPermInv σ) = PMF.pure x := by
  subst hx
  simp [applyPerm, applyPermInv, PRF.wordFun_funWord, PRF.funWord_wordFun]

end BlockCipher

/-- A secure block cipher at the parameters `p`: correctness (`0`) and security (`1`). -/
def BlockCipher (p : BlockCipher.Params) : Primitive where
  Params := BlockCipher.Params
  params := p
  encodeParams := BlockCipher.paramsWord
  Alg := BlockCipher.Alg
  sig := BlockCipher.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then BlockCipher.Correct p impl else BlockCipher.Secure p impl
  cost _ impl := BlockCipher.cost impl

/-- A strongly secure block cipher at the parameters `p`: correctness (`0`) and strong security
(`1`). -/
def StrongBlockCipher (p : BlockCipher.Params) : Primitive where
  Params := BlockCipher.Params
  params := p
  encodeParams := BlockCipher.paramsWord
  Alg := BlockCipher.Alg
  sig := BlockCipher.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then BlockCipher.Correct p impl else BlockCipher.StronglySecure p impl
  cost _ impl := BlockCipher.cost impl

end Foundations
