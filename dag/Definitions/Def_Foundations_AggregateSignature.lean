import Definitions.Def_Foundations_Game

/-!
# Aggregate signatures: secure aggregation and strong binding

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 15.5: an aggregate
signature scheme `SA = (G, S, V, A, VA)` (Definition 15.4, p. 630) is a signature scheme
`(G, S, V)` (Definition 13.1, p. 528) with an aggregation algorithm `A` and an aggregate
verification algorithm `VA`, for at most `N` signers (`maxSigners`). Two primitives share its
syntax:

* `AggregateSignature p`: correctness of `(G, S, V)`, correctness of aggregation, and **secure
  aggregation** (Attack Game 15.2 and Definition 15.5, p. 632), which models rogue public key
  attacks;
* `StronglyBindingAggregateSignature p`: the same and **strong binding** (Attack Game 15.3,
  p. 632, and Definition 15.6, p. 633).

**System parameter.** As for collision resistance (Section 8.1.1, `Def_Foundations_CRHF`), the
scheme has a randomized system-parameter generator `P` whose output `Λ` is given to every
algorithm and to every adversary. Strong binding (Attack Game 15.3) is a keyless search game in
the book ("a strong binding adversary takes no input"): for any compressing scheme (e.g. every
BLS aggregation of Section 15.5.3) a binding collision exists at fixed parameters, and the
machine that prints it costs only about `90` times its length here, where adversaries are charged
for their description, so the keyless notion would be unsatisfiable by the schemes it is meant
for. With `Λ ←R P` drawn before the adversary runs, the collision must be computed as a function
of `Λ` (e.g. of the hash function or group description fixed at setup). A scheme with no system
parameter takes `P` constant; it is then keyless and broken by a hard-wired collision.

**Spaces.** The message space `M` is the set of words whose length lies in `msgLens`. Keys,
signatures and aggregate signatures are the implementation's. A vector `x = (x₁, …, xₙ)` is
given to the algorithms as the single word `encodeTuple [x₁, …, xₙ]`.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `P` | | `Λ` | yes |
| `G` | `Λ` | `pk`, `sk` | yes |
| `S` | `Λ`, `sk`, `m` | `σ` | yes |
| `V` | `Λ`, `pk`, `m`, `σ` | `accept` | no |
| `A` | `Λ`, `pk⃗`, `σ⃗` | `σag` | yes |
| `VA` | `Λ`, `pk⃗`, `m⃗`, `σag` | `accept` | no |

Each receives first the parameters `(1^λ, msgLens, 1^N)`. `V` and `VA` accept by outputting the
word `[true]`. `A` may be probabilistic (the book requires only `VA` to be deterministic).

**Well-formed vectors.** `(pk⃗, m⃗)` is well formed when `pk⃗` and `m⃗` have the same length
`n ≤ N` and every `mᵢ ∈ M` (Definition 15.4: "two equal length vectors", "the length `n` of all
the input vectors is less than some upper-bound parameter `N`").

**Propositions.**

1. `Correct` (Definition 13.1): for every `Λ` that `P` may output, every `(pk, sk)` that `G(Λ)`
   may output and every `m ∈ M`, `Pr[V(Λ, pk, m, S(Λ, sk, m)) = accept] = 1`.
2. `AggCorrect` (Definition 15.4, last bullet): for every `Λ` that `P` may output and all vectors `pk⃗`, `m⃗`, `σ⃗` of the same
   length `n ≤ N` with every `mᵢ ∈ M`, if `V(pkᵢ, mᵢ, σᵢ) = accept` for every `i`, then
   `Pr[VA(pk⃗, m⃗, A(pk⃗, σ⃗)) = accept] = 1`. The public keys are arbitrary words, as in the book.
3. `AggSecure` with `λ` bits (Attack Game 15.2): `Λ ← P`, `(pk, sk) ← G(Λ)`; the adversary
   `A : Machine 1` gets `(params, Λ, pk)` as input; on its only channel it sends signing queries `m⁽ⁱ⁾ ∈ M`,
   answered with `σᵢ ← S(sk, m⁽ⁱ⁾)`; its output word encodes `(pk⃗, m⃗, σag)`. It wins if
   `(pk⃗, m⃗)` is well formed, `VA(pk⃗, m⃗, σag) = accept`, and for some `j`, `pkⱼ = pk` and
   `mⱼ` was not a signing query. Every adversary has `2^λ · ASIGadv[A, SA] ≤ cost A`.
4. `StronglyBinding` with `λ` bits (Attack Game 15.3): `Λ ← P`; an adversary `A : Machine`
   without oracles is run on `(params, Λ)` and outputs `(pk⃗, m⃗, pk⃗', m⃗', σag)`. It is successful if both pairs
   are well formed, `(pk⃗, m⃗) ≠ (pk⃗', m⃗')` and `VA(pk⃗, m⃗, σag) = VA(pk⃗', m⃗', σag) = accept`.
   Every adversary has `2^λ · sbASIGadv[A, SA] ≤ cost A`.

**Parameter conditions.** With `msgLens = ∅` or `maxSigners = 0` the only well-formed vectors
are empty, so `Correct` is vacuous and neither game can be won (secure aggregation needs a
position `j`; binding needs two distinct pairs): the instantiation must take `M ≠ ∅` and `N ≥ 1`.

**Cost.** A cold start of an aggregate of `N = maxSigners` signers: the steps of one run of `P`,
`N` runs each of `G` and `S`, and one run each of `V`, `A` and `VA` at their worst case, plus the
description length of each machine (counted once).

**Modelling choices.**

* `N` is a parameter and the vectors have length at most `N` (the book's "less than"; the
  difference is only in the naming of the bound). Length `0` is allowed, as in the book.
* The system parameter `Λ` (see above) departs from the book's syntax `(G, S, V, A, VA)`; a
  scheme of the book is the case of a constant `P` for secure aggregation, and for strong binding
  `Λ` holds what the book's binding results fix at setup (hash functions, groups).
* The public key is handed to the adversary as part of its input word
  `encodeTuple [params, Λ, pk]`.
* A signing query that is not a message is answered with the empty word and not recorded.
* Forgeries and binding outputs that are not well formed lose (they lie outside the domain of
  `VA`, which Definition 15.4 defines on equal-length vectors of messages). An output word that
  does not encode the required tuple of vectors loses.
* The strong binding adversary "takes no input" in the book; here it is given the public
  parameters and the system parameter `Λ`.
-/

namespace Foundations

open SigabaNeo

namespace AggregateSignature

/-- The parameters of an aggregate signature scheme. -/
structure Params where
  /-- `λ`: the bits of security of secure aggregation and strong binding. -/
  secBits : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- `N`: the largest number of signatures aggregated. -/
  maxSigners : ℕ

/-- The algorithms: `G` (`0`), `S` (`1`), `V` (`2`), `A` (`3`), `VA` (`4`) and `P` (`5`). -/
abbrev Alg := Fin 6

/-- `G`, the algorithm `0`. -/
def Alg.keyGen : Alg := 0

/-- `S`, the algorithm `1`. -/
def Alg.sign : Alg := 1

/-- `V`, the algorithm `2`. -/
def Alg.verify : Alg := 2

/-- `A`, the algorithm `3`. -/
def Alg.aggregate : Alg := 3

/-- `VA`, the algorithm `4`. -/
def Alg.aggVerify : Alg := 4

/-- `P`, the system parameter generator, algorithm `5`. -/
def Alg.setup : Alg := 5

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.keyGen then
    { name := "G", inputs := ["Λ"], outputs := ["pk", "sk"], randomized := true }
  else if a = Alg.sign then
    { name := "S", inputs := ["Λ", "sk", "m"], outputs := ["σ"], randomized := true }
  else if a = Alg.verify then
    { name := "V", inputs := ["Λ", "pk", "m", "σ"], outputs := ["accept"], randomized := false }
  else if a = Alg.aggregate then
    { name := "A", inputs := ["Λ", "pk⃗", "σ⃗"], outputs := ["σag"], randomized := true }
  else if a = Alg.aggVerify then
    { name := "VA", inputs := ["Λ", "pk⃗", "m⃗", "σag"], outputs := ["accept"],
      randomized := false }
  else
    { name := "P", inputs := [], outputs := ["Λ"], randomized := true }

/-- The encoded parameters given to every algorithm: `(1^λ, msgLens, 1^N)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, encFinset p.msgLens, unary p.maxSigners]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

/-- `(pk⃗, m⃗)` is well formed: equal lengths `n ≤ N` and every `mᵢ` a message. -/
def WellFormed (p : Params) (pks ms : List (List Bool)) : Prop :=
  pks.length = ms.length ∧ ms.length ≤ p.maxSigners ∧ ∀ m ∈ ms, IsMsg p m

open Classical in
/-- The vector of words a word encodes (`encodeTuple`), if it encodes one; it is unique since
`encodeTuple` is injective. -/
noncomputable def decodeVec (w : List Bool) : Option (List (List Bool)) :=
  if h : ∃ xs : List (List Bool), encodeTuple xs = w then some (Classical.choose h) else none

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- The law of the system parameter `Λ ←R P`. -/
noncomputable def setup : PMF (List Bool) :=
  out1 impl Alg.setup (paramsWord p) []

variable (Λ : List Bool)

/-- `G(Λ)`: the law of `(pk, sk)`. -/
noncomputable def keyGen : PMF (List Bool × List Bool) :=
  out2 impl Alg.keyGen (paramsWord p) [Λ]

/-- `S(Λ, sk, m)`: the law of the signature. -/
noncomputable def sign (sk m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.sign (paramsWord p) [Λ, sk, m]

/-- `V(Λ, pk, m, σ)`: the law of its output word (a point mass); `[true]` is `accept`. -/
noncomputable def verify (pk m σ : List Bool) : PMF (List Bool) :=
  out1 impl Alg.verify (paramsWord p) [Λ, pk, m, σ]

/-- `A(Λ, pk⃗, σ⃗)`: the law of the aggregate signature. -/
noncomputable def aggregate (pks σs : List (List Bool)) : PMF (List Bool) :=
  out1 impl Alg.aggregate (paramsWord p) [Λ, encodeTuple pks, encodeTuple σs]

/-- `VA(Λ, pk⃗, m⃗, σag)`: the law of its output word (a point mass); `[true]` is `accept`. -/
noncomputable def aggVerify (pks ms : List (List Bool)) (σag : List Bool) : PMF (List Bool) :=
  out1 impl Alg.aggVerify (paramsWord p) [Λ, encodeTuple pks, encodeTuple ms, σag]

/-- The law of `V(Λ, pk, m, S(Λ, sk, m))`. -/
noncomputable def verifyLaw (pk sk m : List Bool) : PMF (List Bool) :=
  (sign p impl Λ sk m).bind (verify p impl Λ pk m)

/-- The law of `VA(Λ, pk⃗, m⃗, A(Λ, pk⃗, σ⃗))`. -/
noncomputable def aggVerifyLaw (pks ms σs : List (List Bool)) : PMF (List Bool) :=
  (aggregate p impl Λ pks σs).bind (aggVerify p impl Λ pks ms)

end Algorithms

/-- Correctness of `(G, S, V)` (Definition 13.1): signatures generated by `S` are accepted. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ Λ ∈ (setup p impl).support, ∀ keys ∈ (keyGen p impl Λ).support, ∀ m : List Bool,
    IsMsg p m → verifyLaw p impl Λ keys.1 keys.2 m [true] = 1

/-- Correctness of aggregation (Definition 15.4): an aggregate of valid signatures is accepted
with probability `1`. -/
def AggCorrect (p : Params) (impl : Impl sig) : Prop :=
  ∀ Λ ∈ (setup p impl).support, ∀ pks ms σs : List (List Bool), WellFormed p pks ms →
    σs.length = ms.length →
    (∀ i < ms.length,
      verify p impl Λ (pks.getD i []) (ms.getD i []) (σs.getD i []) [true] = 1) →
    aggVerifyLaw p impl Λ pks ms σs [true] = 1

/-! ### Attack Game 15.2 -/

/-- The signing challenger with the secret key `sk`; its state is the list of the messages
queried so far. A query that is not a message is answered with the empty word. -/
noncomputable def signOracle (p : Params) (impl : Impl sig) (Λ sk : List Bool) :
    Fin 1 × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun q log =>
  if IsMsg p q.2 then (sign p impl Λ sk q.2).map fun σ => (σ, log ++ [q.2])
  else PMF.pure ([], log)

/-- The outcome of Attack Game 15.2: the challenger's `pk`, the decoded forgery `(pk⃗, m⃗)` (if
the output word encodes `(pk⃗, m⃗, σag)`), the signing queries, and the output of
`VA(pk⃗, m⃗, σag)`. -/
abbrev Outcome :=
  List Bool × Option (List (List Bool) × List (List Bool)) × List (List Bool) × List Bool

/-- The experiment of Attack Game 15.2 (after `Λ ← P`). -/
noncomputable def forgeExp (p : Params) (impl : Impl sig) (A : Machine 1) : PMF Outcome :=
  (setup p impl).bind fun Λ =>
  (keyGen p impl Λ).bind fun keys =>
    (A.runWith (signOracle p impl Λ keys.2) (encodeTuple [paramsWord p, Λ, keys.1]) []).bind
      fun r =>
        match decodeArgs 3 r.1 with
        | some [wpk, wm, σag] =>
          match decodeVec wpk, decodeVec wm with
          | some pks, some ms =>
            (aggVerify p impl Λ pks ms σag).map fun v => (keys.1, some (pks, ms), r.2, v)
          | _, _ => PMF.pure (keys.1, none, r.2, [])
        | _ => PMF.pure (keys.1, none, r.2, [])

/-- The adversary wins Attack Game 15.2: the forgery is well formed and accepted by `VA`, and
some position `j` carries the challenger's key `pk` with a message `mⱼ` never queried. -/
def Wins (p : Params) (o : Outcome) : Prop :=
  match o.2.1 with
  | some (pks, ms) =>
    WellFormed p pks ms ∧ o.2.2.2 = [true] ∧
      ∃ j < ms.length, pks.getD j [] = o.1 ∧ ms.getD j [] ∉ o.2.2.1
  | none => False

/-- Secure aggregation with `λ` bits (Definition 15.5): every adversary has
`cost / ASIGadv ≥ 2^λ`. -/
def AggSecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (forgeExp p impl A) (Wins p))

/-! ### Attack Game 15.3 -/

/-- The outcome of Attack Game 15.3: the decoded `(pk⃗, m⃗, pk⃗', m⃗')` (if the output word
encodes `(pk⃗, m⃗, pk⃗', m⃗', σag)`) with the outputs of `VA(pk⃗, m⃗, σag)` and
`VA(pk⃗', m⃗', σag)`. -/
abbrev BindOutcome :=
  Option ((List (List Bool) × List (List Bool)) × (List (List Bool) × List (List Bool))) ×
    List Bool × List Bool

/-- The experiment of Attack Game 15.3: `Λ ← P`, the adversary runs on the parameters and `Λ`,
and the aggregate signature it outputs is verified against both pairs under `Λ`. -/
noncomputable def bindExp (p : Params) (impl : Impl sig) (A : Machine) : PMF BindOutcome :=
  (setup p impl).bind fun Λ =>
  (A.run (encodeTuple [paramsWord p, Λ])).bind fun w =>
    match decodeArgs 5 w with
    | some [wpk, wm, wpk', wm', σag] =>
      match decodeVec wpk, decodeVec wm, decodeVec wpk', decodeVec wm' with
      | some pks, some ms, some pks', some ms' =>
        (aggVerify p impl Λ pks ms σag).bind fun v =>
          (aggVerify p impl Λ pks' ms' σag).map fun v' => (some ((pks, ms), (pks', ms')), v, v')
      | _, _, _, _ => PMF.pure (none, [], [])
    | _ => PMF.pure (none, [], [])

/-- The adversary is successful in Attack Game 15.3: two distinct well-formed pairs on which the
same aggregate signature is accepted. -/
def BindWins (p : Params) (o : BindOutcome) : Prop :=
  match o.1 with
  | some (x, x') =>
    WellFormed p x.1 x.2 ∧ WellFormed p x'.1 x'.2 ∧ x ≠ x' ∧ o.2.1 = [true] ∧ o.2.2 = [true]
  | none => False

/-- Strong binding with `λ` bits (Definition 15.6): every adversary has
`cost / sbASIGadv ≥ 2^λ`. -/
def StronglyBinding (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (prob (bindExp p impl A) (BindWins p))

/-- The cost of a cold start of an aggregate of `N = maxSigners` signers: one run of `P`, `N` runs
each of `G` and `S` (the signers' keys and signatures), one run each of `V`, `A` and `VA`, at their
worst-case steps, plus the description length of each machine (counted once). -/
def cost (p : Params) (impl : Impl sig) : ℕ :=
  (impl.machine Alg.setup).time + p.maxSigners * (impl.machine Alg.keyGen).time +
    p.maxSigners * (impl.machine Alg.sign).time + (impl.machine Alg.verify).time +
    (impl.machine Alg.aggregate).time + (impl.machine Alg.aggVerify).time +
    ((impl.machine Alg.setup).descLen + (impl.machine Alg.keyGen).descLen +
      (impl.machine Alg.sign).descLen + (impl.machine Alg.verify).descLen +
      (impl.machine Alg.aggregate).descLen + (impl.machine Alg.aggVerify).descLen)

/-! ### Sanity lemmas -/

/-- `decodeVec` inverts `encodeTuple`. -/
theorem decodeVec_encodeTuple (xs : List (List Bool)) : decodeVec (encodeTuple xs) = some xs := by
  have h : ∃ ys : List (List Bool), encodeTuple ys = encodeTuple xs := ⟨xs, rfl⟩
  unfold decodeVec
  rw [dite_eq_left h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h))

/-- A forgery with no position carrying the challenger's key never wins: rogue keys alone are
not a forgery. -/
theorem not_wins_of_no_pk (p : Params) (pk : List Bool) (pks ms : List (List Bool))
    (log : List (List Bool)) (v : List Bool) (h : ∀ j, pks.getD j [] ≠ pk) :
    ¬ Wins p (pk, some (pks, ms), log, v) := fun hw =>
  let ⟨j, _, hj, _⟩ := hw.2.2
  h j hj

end AggregateSignature

/-- A secure aggregate signature scheme at the parameters `p`: correctness of `(G, S, V)` (`0`),
correctness of aggregation (`1`) and secure aggregation (Definition 15.5, `2`). -/
def AggregateSignature (p : AggregateSignature.Params) : Primitive where
  Params := AggregateSignature.Params
  params := p
  encodeParams := AggregateSignature.paramsWord
  Alg := AggregateSignature.Alg
  sig := AggregateSignature.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then AggregateSignature.Correct p impl
    else if i = 1 then AggregateSignature.AggCorrect p impl
    else AggregateSignature.AggSecure p impl
  cost p impl := AggregateSignature.cost p impl

/-- A secure and strongly binding aggregate signature scheme at the parameters `p`: correctness of
`(G, S, V)` (`0`), correctness of aggregation (`1`), secure aggregation (Definition 15.5, `2`) and
strong binding (Definition 15.6, `3`). -/
def StronglyBindingAggregateSignature (p : AggregateSignature.Params) : Primitive where
  Params := AggregateSignature.Params
  params := p
  encodeParams := AggregateSignature.paramsWord
  Alg := AggregateSignature.Alg
  sig := AggregateSignature.sig
  PropIndex := Fin 4
  prop i p impl :=
    if i = 0 then AggregateSignature.Correct p impl
    else if i = 1 then AggregateSignature.AggCorrect p impl
    else if i = 2 then AggregateSignature.AggSecure p impl
    else AggregateSignature.StronglyBinding p impl
  cost p impl := AggregateSignature.cost p impl

end Foundations
