import Definitions.Def_Foundations_Game

/-!
# Signature schemes: secure, strongly secure, `q`-time and strongly `q`-time

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapters 13 and 14: a signature
scheme `S = (G, S, V)` defined over `(M, Σ)` (Definition 13.1, p. 528). Four primitives share its
syntax and its correctness:

* `Signature p`: **secure** signatures (Attack Game 13.1, p. 529; Definition 13.2, p. 530),
  existential unforgeability under a chosen message attack;
* `StronglySecureSignature p`: **strongly secure** signatures (Attack Game 13.2 and
  Definition 13.3, p. 530): the forged pair `(m, σ)` itself must be new;
* `QTimeSignature q p`: **secure `q`-time** signatures (Definition 14.1, p. 583): Attack Game 13.1
  against adversaries that issue at most `q` signing queries (`q = 1`: one-time signatures);
* `StronglySecureQTimeSignature q p`: **strongly secure `q`-time** signatures (Definition 14.2,
  p. 584): Attack Game 13.2 against adversaries that issue at most `q` signing queries.

**Spaces.** The message space `M` is the set of words whose length lies in `msgLens`. Keys and
the signature space `Σ` are the implementation's (every word may be offered as a signature).

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `G` | | `pk`, `sk` | yes |
| `S` | `sk`, `m` | `σ` | yes |
| `V` | `pk`, `m`, `σ` | `accept` | no |

Each receives first the parameters `(1^λ, msgLens)`. `V` accepts by outputting the word `[true]`
(the book's `accept`); every other output word is `reject`.

**Propositions.**

1. `Correct` (Definition 13.1, last bullet): for every `(pk, sk)` that `G` may output and every
   `m ∈ M`, `Pr[V(pk, m, S(sk, m)) = accept] = 1`.
2. `Secure` with `λ` bits (Attack Game 13.1): `(pk, sk) ← G()`; the adversary `A : Machine 1`
   gets `(params, pk)` as input; on its only channel it sends signing queries `mᵢ ∈ M`, answered
   with `σᵢ ← S(sk, mᵢ)`; its output word encodes the candidate forgery `(m, σ)`
   (`encodeTuple [m, σ]`). `A` wins if `m ∈ M`, `V(pk, m, σ) = accept` and `m ∉ {m₁, m₂, …}`.
   Every adversary has `2^λ · SIGadv[A, S] ≤ cost A`.
3. `StronglySecure` (Attack Game 13.2): the same, except that the last condition is
   `(m, σ) ∉ {(m₁, σ₁), (m₂, σ₂), …}`; `2^λ · stSIGadv[A, S] ≤ cost A`.
4. `QTimeSecure q`, `StronglyQTimeSecure q` (Definitions 14.1, 14.2): as 2 and 3, against
   adversaries that issue at most `q` signing queries.

**Parameter conditions.** With `msgLens = ∅` the message space is empty, so `Correct` is vacuous
and no forgery can win: every implementation (even constant machines) is then an instance. The
instantiation must take `M ≠ ∅` (and `q ≥ 1` for the `q`-time notions to say anything).

**Cost.** The steps of one run each of `G`, `S` and `V` at their worst case (the machine's clock),
plus the description length of each machine.

**Modelling choices.**

* The public key is handed to the adversary as part of its input word
  `encodeTuple [params, pk]` (the book's "sends `pk` to `A`").
* A query that is not a message (a word whose length is not in `msgLens`) is answered with the
  empty word and not recorded.
* "Adversaries that issue at most `q` signing queries" (Definitions 14.1, 14.2) is enforced by the
  challenger: the queries after the `q`-th are answered with the empty word and not recorded. A
  machine that sends more queries behaves as one that stops after `q` and simulates the empty
  answers, so this is the book's class of adversaries.
* The forgery must lie in `M × Σ` (Attack Game 13.1); an output word that encodes no pair, or a
  pair whose first component is not a message, loses.
-/

namespace Foundations

open SigabaNeo

namespace Signature

/-- The parameters of a signature scheme. -/
structure Params where
  /-- `λ`: the bits of security of unforgeability. -/
  secBits : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ

/-- The algorithms: `G` (`0`), `S` (`1`) and `V` (`2`). -/
abbrev Alg := Fin 3

/-- `G`, the algorithm `0`. -/
def Alg.keyGen : Alg := 0

/-- `S`, the algorithm `1`. -/
def Alg.sign : Alg := 1

/-- `V`, the algorithm `2`. -/
def Alg.verify : Alg := 2

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.keyGen then
    { name := "G", inputs := [], outputs := ["pk", "sk"], randomized := true }
  else if a = Alg.sign then
    { name := "S", inputs := ["sk", "m"], outputs := ["σ"], randomized := true }
  else
    { name := "V", inputs := ["pk", "m", "σ"], outputs := ["accept"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, encFinset p.msgLens]

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `G()`: the law of `(pk, sk)`. -/
noncomputable def keyGen : PMF (List Bool × List Bool) :=
  out2 impl Alg.keyGen (paramsWord p) []

/-- `S(sk, m)`: the law of the signature. -/
noncomputable def sign (sk m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.sign (paramsWord p) [sk, m]

/-- `V(pk, m, σ)`: the law of its output word (a point mass: `V` is deterministic); `[true]` is
`accept`. -/
noncomputable def verify (pk m σ : List Bool) : PMF (List Bool) :=
  out1 impl Alg.verify (paramsWord p) [pk, m, σ]

/-- The law of `V(pk, m, S(sk, m))`. -/
noncomputable def verifyLaw (pk sk m : List Bool) : PMF (List Bool) :=
  (sign p impl sk m).bind (verify p impl pk m)

end Algorithms

/-- Correctness (Definition 13.1): for every key pair `G` may output and every message, a
signature generated by `S` is accepted by `V` with probability `1`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ keys ∈ (keyGen p impl).support, ∀ m : List Bool, IsMsg p m →
    verifyLaw p impl keys.1 keys.2 m [true] = 1

/-! ### Attack Games 13.1 and 13.2 -/

/-- The signing challenger with the secret key `sk`. Its state is the list of the signing queries
answered so far with their answers `(mᵢ, σᵢ)`. A query that is not a message, or (when `lim` is
`some q`) a query after the `q`-th, is answered with the empty word and not recorded. -/
noncomputable def signOracle (p : Params) (impl : Impl sig) (lim : Option ℕ) (sk : List Bool) :
    Fin 1 × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) := fun q log =>
  if IsMsg p q.2 ∧ lim.all (fun n => decide (log.length < n)) = true then
    (sign p impl sk q.2).map fun σ => (σ, log ++ [(q.2, σ)])
  else PMF.pure ([], log)

/-- The outcome of a forgery experiment: the decoded forgery `(m, σ)` (if the output word encodes
a pair), the signing queries with their answers, and the output word of `V(pk, m, σ)`. -/
abbrev Outcome := Option (List Bool × List Bool) × List (List Bool × List Bool) × List Bool

/-- The forgery experiment of Attack Games 13.1 and 13.2 (with at most `q` signing queries when
`lim = some q`): `(pk, sk) ← G()`, the adversary runs on `(params, pk)` against the signing
challenger, and its candidate forgery `(m, σ)` is verified with `V(pk, m, σ)`. -/
noncomputable def forgeExp (p : Params) (impl : Impl sig) (lim : Option ℕ) (A : Machine 1) :
    PMF Outcome :=
  (keyGen p impl).bind fun keys =>
    (A.runWith (signOracle p impl lim keys.2) (encodeTuple [paramsWord p, keys.1]) []).bind
      fun r =>
        match decodeArgs 2 r.1 with
        | some [m, σ] => (verify p impl keys.1 m σ).map fun v => (some (m, σ), r.2, v)
        | _ => PMF.pure (none, r.2, [])

/-- The adversary wins Attack Game 13.1: `m ∈ M`, `V(pk, m, σ) = accept`, and `m` was not a
signing query. -/
def Wins (p : Params) (o : Outcome) : Prop :=
  match o.1 with
  | some (m, _) => IsMsg p m ∧ o.2.2 = [true] ∧ m ∉ o.2.1.map Prod.fst
  | none => False

/-- The adversary wins Attack Game 13.2: `m ∈ M`, `V(pk, m, σ) = accept`, and `(m, σ)` was not
a signing query with its answer. -/
def StronglyWins (p : Params) (o : Outcome) : Prop :=
  match o.1 with
  | some (m, σ) => IsMsg p m ∧ o.2.2 = [true] ∧ (m, σ) ∉ o.2.1
  | none => False

/-- Security with `λ` bits (Definition 13.2): every adversary has `cost / SIGadv ≥ 2^λ`. -/
def Secure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (forgeExp p impl none A) (Wins p))

/-- Strong security with `λ` bits (Definition 13.3): every adversary has
`cost / stSIGadv ≥ 2^λ`. -/
def StronglySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (forgeExp p impl none A) (StronglyWins p))

/-- `q`-time security with `λ` bits (Definition 14.1): every adversary issuing at most `q`
signing queries has `cost / SIGadv ≥ 2^λ`. -/
def QTimeSecure (q : ℕ) (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (forgeExp p impl (some q) A) (Wins p))

/-- Strong `q`-time security with `λ` bits (Definition 14.2): every adversary issuing at most `q`
signing queries has `cost / stSIGadv ≥ 2^λ`. -/
def StronglyQTimeSecure (q : ℕ) (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (forgeExp p impl (some q) A) (StronglyWins p))

/-- The cost: one run each of `G`, `S` and `V` at their worst-case steps, plus the description
length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.keyGen).time + (impl.machine Alg.sign).time +
    (impl.machine Alg.verify).time +
    ((impl.machine Alg.keyGen).descLen + (impl.machine Alg.sign).descLen +
      (impl.machine Alg.verify).descLen)

/-! ### Sanity lemmas -/

/-- The probability of an event is monotone in the event. -/
theorem prob_mono {α : Type} (μ : PMF α) {E F : α → Prop} (h : ∀ a, E a → F a) :
    prob μ E ≤ prob μ F := by
  unfold prob
  have hF : μ.toOuterMeasure {a | F a} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((μ.toOuterMeasure_mono (Set.subset_univ _)).trans
        (le_of_eq ((μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _))))
  exact ENNReal.toReal_mono hF (μ.toOuterMeasure_mono fun a ha => h a ha.1)

/-- A win of Attack Game 13.1 is a win of Attack Game 13.2. -/
theorem wins_stronglyWins (p : Params) (o : Outcome) (h : Wins p o) : StronglyWins p o := by
  unfold Wins at h
  unfold StronglyWins
  match hm : o.1 with
  | none => rw [hm] at h; exact h.elim
  | some (m, σ) =>
    rw [hm] at h
    refine ⟨h.1, h.2.1, fun hmem => h.2.2 ?_⟩
    exact List.mem_map.mpr ⟨(m, σ), hmem, rfl⟩

/-- Strong security implies security (Definition 13.3 strengthens Definition 13.2). -/
theorem StronglySecure.secure {p : Params} {impl : Impl sig} (h : StronglySecure p impl) :
    Secure p impl := fun A =>
  le_trans (mul_le_mul_of_nonneg_left
    (prob_mono _ (wins_stronglyWins p)) (by positivity)) (h A)

/-- Strong `q`-time security implies `q`-time security. -/
theorem StronglyQTimeSecure.qTimeSecure {q : ℕ} {p : Params} {impl : Impl sig}
    (h : StronglyQTimeSecure q p impl) : QTimeSecure q p impl := fun A =>
  le_trans (mul_le_mul_of_nonneg_left
    (prob_mono _ (wins_stronglyWins p)) (by positivity)) (h A)

end Signature

/-- A secure signature scheme at the parameters `p`: correctness (`0`) and security
(Definition 13.2, `1`). -/
def Signature (p : Signature.Params) : Primitive where
  Params := Signature.Params
  params := p
  encodeParams := Signature.paramsWord
  Alg := Signature.Alg
  sig := Signature.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then Signature.Correct p impl else Signature.Secure p impl
  cost _ impl := Signature.cost impl

/-- A strongly secure signature scheme at the parameters `p`: correctness (`0`) and strong
security (Definition 13.3, `1`). -/
def StronglySecureSignature (p : Signature.Params) : Primitive where
  Params := Signature.Params
  params := p
  encodeParams := Signature.paramsWord
  Alg := Signature.Alg
  sig := Signature.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then Signature.Correct p impl else Signature.StronglySecure p impl
  cost _ impl := Signature.cost impl

/-- A secure `q`-time signature scheme at the parameters `p`: correctness (`0`) and `q`-time
security (Definition 14.1, `1`). -/
def QTimeSignature (q : ℕ) (p : Signature.Params) : Primitive where
  Params := Signature.Params
  params := p
  encodeParams := Signature.paramsWord
  Alg := Signature.Alg
  sig := Signature.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then Signature.Correct p impl else Signature.QTimeSecure q p impl
  cost _ impl := Signature.cost impl

/-- A strongly secure `q`-time signature scheme at the parameters `p`: correctness (`0`) and
strong `q`-time security (Definition 14.2, `1`). -/
def StronglySecureQTimeSignature (q : ℕ) (p : Signature.Params) : Primitive where
  Params := Signature.Params
  params := p
  encodeParams := Signature.paramsWord
  Alg := Signature.Alg
  sig := Signature.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then Signature.Correct p impl else Signature.StronglyQTimeSecure q p impl
  cost _ impl := Signature.cost impl

end Foundations
