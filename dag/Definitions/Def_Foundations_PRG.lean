import Definitions.Def_Foundations_Game

/-!
# Pseudo-random generators: security and unpredictability

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 3: a pseudo-random
generator (PRG) `G` defined over `(S, R)` (Section 3.1.1, p. 46). Two primitives share
its algorithms:

* `PRG p`: well-formedness and **security** (Attack Game 3.1, p. 46–47, and Definition 3.1,
  p. 47);
* `UnpredictablePRG p`: well-formedness and **unpredictability** (Attack Game 3.2 and
  Definition 3.3, p. 64; the next-bit test of Section 3.5).

**Spaces.** The seed space is `S = {0,1}^ℓ` (`seedLen`) and the output space `R = {0,1}^L`
(`outLen`), the "typical" spaces of Section 3.1.1. Both are parameters: the propositions read
them. The seed is uniform (`s ←R S`), drawn by the experiment.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `G` | `s` | `r` | no |

`G` receives first the parameters `(1^λ, 1^ℓ, 1^L)`. It is deterministic ("an efficient,
deterministic algorithm", Section 3.1.1).

**Propositions.**

1. `WellFormed`: for every seed `s ∈ {0,1}^ℓ`, `G(s)` has exactly `L` bits (`G` maps `S` into
   `R`).
2. `Secure` with `λ` bits (Attack Game 3.1): the adversary is a machine without oracles; in
   Experiment `0` it receives `G(s)` for `s ←R {0,1}^ℓ`, in Experiment `1` a uniform
   `r ←R {0,1}^L`, each together with the parameters `(1^λ, 1^ℓ, 1^L)`. For every adversary,
   `2^λ · PRGadv[A, G]² ≤ cost A`, where `PRGadv[A, G] = |Pr[W₀] − Pr[W₁]|` and `W_b` is the event
   that `A` outputs `1` (the word `[true]`) in Experiment `b`. This is the decision problem
   `Problem.decision` with real instances `G(s)` and ideal instances `r` (as in `Def_WE`).
3. `Unpredictable` with `λ` bits (Attack Game 3.2): the adversary `A : Machine 1` sends an index
   `i` with `0 ≤ i ≤ L − 1` (the word `1^i`) on its only channel; the challenger, who has drawn
   `s ←R S` and computed `r ← G(s)`, answers `r[0 .. i − 1]` (the first `i` bits). `A` then
   outputs a guess `g`; it wins if `g = r[i]`. For every adversary,
   `2^λ · Predadv[A, G]² ≤ cost A`, where `Predadv[A, G] = |Pr[A wins] − 1/2|`.

**Cost.** The steps of one run of `G` at its worst case (the machine's clock), plus its
description length.

**Parameter conditions.** Nothing requires `L > ℓ`: at `L ≤ ℓ` a truncating `G` is perfectly
secure, so the notion is only meaningful (a stretching generator) when the instantiation takes
`L > ℓ`; at `L = 0` unpredictability is false for every `G` (below).

**Modelling choices.**

* Adversaries are explicit machines and "negligible advantage for every efficient adversary"
  becomes the concrete bound `cost / advantage² ≥ 2^λ` (see `Def_Foundations_Game`).
* Attack Game 3.2: the output word `[true]` is the guess `1` and every other word the guess `0`
  (the convention of `outputsOne`), so that no output loses with certainty (losing with certainty
  would have advantage `1/2`). Only the first query naming a valid index `i < L` is answered;
  other queries (malformed, out of range, or later) are answered with the empty word. If the
  adversary never sends a valid index, the game is played with `i = 0`: the adversary has received
  the empty prefix `r[0 .. −1]`, which is exactly what it would have received for `i = 0`. The book
  assumes `L ≥ 1`; at `L = 0` there is no bit to predict and the proposition fails (the guess `0`
  matches the default bit `false`).
* Correctness-like well-formedness (proposition 1) is not stated in the book, which takes
  `G : S → R` as given; it is the typing of `G`.
-/

namespace Foundations

open SigabaNeo

namespace PRG

/-- The parameters of a PRG. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `ℓ`: seeds are uniform in `{0,1}^ℓ`. -/
  seedLen : ℕ
  /-- `L`: outputs lie in `{0,1}^L`. -/
  outLen : ℕ

/-- The algorithms: `G` (`0`). -/
abbrev Alg := Fin 1

/-- `G`, the algorithm `0`. -/
def Alg.gen : Alg := 0

/-- The signature of `G`. -/
def sig (_ : Alg) : AlgSig :=
  { name := "G", inputs := ["s"], outputs := ["r"], randomized := false }

/-- The encoded parameters given to `G`: `(1^λ, 1^ℓ, 1^L)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.seedLen, unary p.outLen]

/-- `G(s)`: the law of the output (a point mass: `G` is deterministic). -/
noncomputable def gen (p : Params) (impl : Impl sig) (s : List Bool) : PMF (List Bool) :=
  out1 impl Alg.gen (paramsWord p) [s]

/-- Well-formedness: on every seed of `ℓ` bits, `G` outputs `L` bits. -/
def WellFormed (p : Params) (impl : Impl sig) : Prop :=
  ∀ s : List Bool, s.length = p.seedLen → ∀ r ∈ (gen p impl s).support, r.length = p.outLen

/-! ### Security (Attack Game 3.1) -/

/-- The adversary's input: the parameters and the string `r`. -/
def challengeWord (p : Params) (r : List Bool) : List Bool :=
  encodeTuple [paramsWord p, r]

/-- Experiment `0`: `s ←R {0,1}^ℓ`, `r ← G(s)`; the adversary is given `r`. -/
noncomputable def realInstance (p : Params) (impl : Impl sig) : PMF (List Bool) :=
  (uniformWord p.seedLen).bind fun s => (gen p impl s).map (challengeWord p)

/-- Experiment `1`: `r ←R {0,1}^L`; the adversary is given `r`. -/
noncomputable def idealInstance (p : Params) : PMF (List Bool) :=
  (uniformWord p.outLen).map (challengeWord p)

/-- The decision problem of Attack Game 3.1: `G(s)` (real) against a uniform `r` (ideal). -/
noncomputable def problem (p : Params) (impl : Impl sig) : Problem :=
  Problem.decision (realInstance p impl) (idealInstance p)

/-- Security with `λ` bits (Definition 3.1): every adversary has `cost / PRGadv² ≥ 2^λ`. -/
def Secure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine,
    IndistBits p.secBits A.cost (A.acceptProb (realInstance p impl))
      (A.acceptProb (idealInstance p))

/-- `Secure` is the statement that the decision problem `problem` has `λ` bits of hardness. -/
theorem secure_iff_hardAt (p : Params) (impl : Impl sig) :
    Secure p impl ↔ (problem p impl).HardAt p.secBits :=
  Iff.rfl

/-! ### Unpredictability (Attack Game 3.2) -/

/-- The challenger of Attack Game 3.2, with `r = G(s)`: the first query `1^i` with `i < L` is
answered with `r[0 .. i − 1]`; the state records the index, once chosen. -/
noncomputable def predOracle (p : Params) (r : List Bool) :
    Fin 1 × List Bool → StateT (Option ℕ) PMF (List Bool) := fun q st =>
  match st with
  | some _ => PMF.pure ([], st)
  | none =>
    if q.2 = unary q.2.length ∧ q.2.length < p.outLen then
      PMF.pure (r.take q.2.length, some q.2.length)
    else PMF.pure ([], st)

/-- The adversary wins: its guess (`1` for the output `[true]`, `0` otherwise) is `r[i]`, where
`i` is the index it chose (`0` if it chose none). -/
def predWins (r : List Bool) (x : List Bool × Option ℕ) : Prop :=
  (x.1 = [true]) = (r.getD (x.2.getD 0) false = true)

/-- Attack Game 3.2: `s ←R {0,1}^ℓ`, `r ← G(s)`, then the adversary runs on `(1^λ, 1^ℓ, 1^L)`
against the challenger; the law of `r` with the adversary's output and chosen index. -/
noncomputable def predExp (p : Params) (impl : Impl sig) (A : Machine 1) :
    PMF (List Bool × (List Bool × Option ℕ)) :=
  (uniformWord p.seedLen).bind fun s => (gen p impl s).bind fun r =>
    (A.runWith (predOracle p r) (paramsWord p) none).map fun x => (r, x)

/-- `Pr[A wins]` in Attack Game 3.2. -/
noncomputable def predWinProb (p : Params) (impl : Impl sig) (A : Machine 1) : ℝ :=
  prob (predExp p impl A) fun z => predWins z.1 z.2

/-- Unpredictability with `λ` bits (Definition 3.3): every adversary has
`cost / Predadv² ≥ 2^λ`, where `Predadv = |Pr[A wins] − 1/2|`. -/
def Unpredictable (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, IndistBits p.secBits A.cost (predWinProb p impl A) (1 / 2)

/-- The cost: one run of `G` at its worst-case steps, plus its description length. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.gen).time + (impl.machine Alg.gen).descLen

/-! ### Sanity -/

/-- The adversary's input determines the string `r`. -/
theorem challengeWord_injective (p : Params) : Function.Injective (challengeWord p) := by
  intro r r' h
  have h' := encodeTuple_injective h
  simp only [List.cons.injEq] at h'
  exact h'.2.1

end PRG

/-- A secure PRG at the parameters `p`: well-formedness (`0`) and security (`1`). -/
def PRG (p : PRG.Params) : Primitive where
  Params := PRG.Params
  params := p
  encodeParams := PRG.paramsWord
  Alg := PRG.Alg
  sig := PRG.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PRG.WellFormed p impl else PRG.Secure p impl
  cost _ impl := PRG.cost impl

/-- An unpredictable PRG at the parameters `p`: well-formedness (`0`) and unpredictability
(`1`). -/
def UnpredictablePRG (p : PRG.Params) : Primitive where
  Params := PRG.Params
  params := p
  encodeParams := PRG.paramsWord
  Alg := PRG.Alg
  sig := PRG.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PRG.WellFormed p impl else PRG.Unpredictable p impl
  cost _ impl := PRG.cost impl

end Foundations
