import Definitions.Def_Foundations_Signature
import Definitions.Def_Foundations_KDF
import Definitions.Def_Foundations_NumberKit
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Lamport's one-time signature over a one-way function

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 14.1 (pp. 584–585): the
basic Lamport signature scheme `S_L = (G, S, V)` over a one-way function `f : X → Y`, and
**Theorem 14.1** (p. 584) with its extension to `v`-bit messages: if `f` is one-way, `S_L` is a
secure one-time signature. The book proves the one-bit case with the loss `2` (Lemma 13.5 with
`t = 2`) and gets `v` bits as a corollary (Theorem 14.2 / Exercise 13.2); the direct reduction
below guesses one of the `2v` positions and loses `2v`.

This file is the probabilistic core of the theorem for the primitives `Foundations.IterOneWay`
with `d = 1` (one-wayness of `f : {0,1}^n → {0,1}^n`, Attack Game 14.1 with `j = 1`, which is the
one-way game of Section 8.11; `Def_Foundations_KDF`) and `Foundations.QTimeSignature 1`
(`Def_Foundations_Signature`), for **any** implementation whose algorithms have the laws of the
Lamport scheme (`IsLamport`). The explicit machines are separate theorem nodes.

## The scheme (`Params`: `λ` = `secBits`, `n` = `len`, `v` = `msgLen`)

Messages are the words of `v` bits (`sigParams p`: `msgLens = {v}`). Positions of the key are
numbered `pos i b = 2i + b` for `i < v`, `b ∈ {0, 1}` (the book's `x_{i+1, b}`).

| Algorithm | Law |
| --- | --- |
| `G()` | `xs ←R ({0,1}^n)^{2v}` (`uniformWords n (2v)`); `pk = ⟨f(x₀), …, f(x_{2v−1})⟩`, `sk = ⟨x₀, …, x_{2v−1}⟩` |
| `S(sk, m)` | `σ = ⟨x_{pos 0 m₀}, …, x_{pos (v−1) m_{v−1}}⟩` (`selectKeys`) |
| `V(pk, m, σ)` | accept iff `σ = ⟨σ₀, …, σ_{v−1}⟩` with `σᵢ ∈ {0,1}^n` and `f(σᵢ) = y_{pos i mᵢ}` (`Accepts`) |

`⟨…⟩` is the tuple encoding `encodeTuple`. `IsLamport p f impl` states these laws (`S` on every
well-formed secret key, `V` on every public key of `2v` entries). `Computes q g f` says the
one-way implementation `g` computes the function `f` on `{0,1}^n` (its law is the point mass
`f x`; a deterministic machine always computes some `f`, theorem node
`Foundations.IterOneWay.eval_pure`).

## The reduction (Theorem 14.1)

`B` (against Attack Game 14.1 with `d = 1`): sample a position `j ← ρ` (a law on `ℕ`; with fair
coins, `ρ = NumberKit.expSampler (2v) t`, i.e. `r ←R {0,…,2^t−1}`, `j = r mod 2v`), sample
`xs ←R ({0,1}^n)^{2v}`, query `1^1` and get `y = f(x)` for the challenger's `x ←R {0,1}^n`,
run `A` on the public key `(xs.map f).set j y` answering its signing query `m` with
`S(xs, m)` unless that signature contains position `j` (`Needs j m`; then the answer is the empty
word: `B` cannot answer, the book's "abort"), and output entry `⌊j/2⌋` of the signature of the
forgery (`post`). `ReductionLaw` states this as the exact joint law of `B`'s output and the
challenger's state; `B` need not check the abort condition at the end (a forgery that wins at
position `j` never follows a query that needs `j`).

**The bound.** `oneTimeSecure_of_reduction`: if `g` computes `f` and is one-way with `k` bits,
`ρ` gives every position `j < 2v` probability at least `1/c` (`1 ≤ c · ρ j`), and every
adversary `A` has a `B` with the reduction law and `cost B ≤ F · cost A`, then `impl` is a secure
one-time signature with `λ` bits whenever `2^λ · c · F ≤ 2^k`:

  `SIGadv[A] ≤ c · OWadv[B]`, hence `λ = k − log₂(c · F)` bits.

`c = 2v` exactly when `2v ∣ 2^t` (`v` a power of two: `posFactor_of_dvd`); in general the
fair-coin sampler gives `c = posFactor (2v) t = 2^t / ⌊2^t / 2v⌋ ≤ 2v · 2^t / (2^t − 2v)`
(`expSampler_posFactor`); since `⌊2^t / 2v⌋ ≥ (2^t − 2v + 1) / 2v`, it tends to `2v` as `t`
grows (a remark, not used).

**Proof (`forge_le_iow`).** In the real game (keys `xs`) a winning forgery `(m', σ')` differs from the
(at most one) signed message `m` at some `i < v`; the position `j = pos i m'ᵢ` is then *good*:
no query needs it, and `σ'ᵢ` is a preimage of `y_j` (`win_imp_good`). Union bound over the `2v`
positions (`Σ_j Pr[good j]`); for a fixed `j`, the real and the simulated signing oracles are
identical until a query needs `j` (`identicalUntilBad`, cslib-frontier's
`ProbOracleComp.IdenticalUntilBad`), so `Pr_real[good j] = Pr_sim[good j]`; in the simulation,
a good `j` makes `B` win; and `B`'s law, after resampling the unused entry `j` of `xs`
(`uniformWords_resample`), is the simulation with `xs_j` the challenger's `x`. Finally
`Σ_{j<2v} Pr[B wins | j] ≤ c · Σ_j ρ(j) Pr[B wins | j] ≤ c · OWadv[B]`.

**Correctness** (`correct_of_isLamport`): an honest signature decodes into `v` words of `n` bits
whose images are the right public-key entries.

**Modelling choices.**

* `X = Y = {0,1}^n` (the primitive `IterOneWay`); signatures must consist of `n`-bit words (the
  book's `σ ∈ X^v`), which the reduction needs (an inverse must lie in `X`).
* The book's `B` aborts when the signing query needs `x_j`; here it answers the empty word and
  continues; the law-level argument only counts runs without such a query.
* The cost factor `F` of the reduction is a hypothesis (the wrapper's cost is the subject of the
  machine node `Foundations.Lamport.reduction_exists`).

**Theorem nodes.** `Foundations.IterOneWay.eval_pure` (a one-way implementation computes a
function), `Foundations.Lamport.impl_exists` (machines with the Lamport laws, cost `≤ C · cost g`),
`Foundations.Lamport.reduction_exists` (the machine `B` with the fair-coin position sampler and
`cost B ≤ F · cost g · cost A`), and `Foundations.Lamport.oneTime_spec`, which combines them with
`correct_of_isLamport` and `oneTimeSecure_of_reduction`.
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace Lamport

/-! ### Parameters -/

/-- The parameters of the Lamport scheme. -/
structure Params where
  /-- `λ`: the bits of one-time security claimed for the signature scheme. -/
  secBits : ℕ
  /-- `n`: `X = Y = {0,1}^n`. -/
  len : ℕ
  /-- `v`: messages are the words of `v` bits. -/
  msgLen : ℕ

/-- The signature scheme's parameters: `λ` bits, messages `{0,1}^v`. -/
def sigParams (p : Params) : Signature.Params :=
  { secBits := p.secBits, msgLens := {p.msgLen} }

/-- The one-way function's parameters: `k` bits, `X = {0,1}^n`, `d = 1` iterate. -/
def owParams (k n : ℕ) : IterOneWay.Params :=
  { secBits := k, len := n, iters := 1 }

theorem isMsg_sigParams {p : Params} {m : List Bool} :
    Signature.IsMsg (sigParams p) m ↔ m.length = p.msgLen := by
  simp [Signature.IsMsg, HasLen, sigParams]

/-- The one-way implementation `g` computes `f` on `{0,1}^n`. -/
def Computes (q : IterOneWay.Params) (g : Impl IterOneWay.sig) (f : List Bool → List Bool) :
    Prop :=
  ∀ x : List Bool, x.length = q.len → IterOneWay.eval q g x = PMF.pure (f x)

/-! ### The scheme as functions -/

/-- `k` independent uniform words of `n` bits. -/
noncomputable def uniformWords (n : ℕ) : ℕ → PMF (List (List Bool))
  | 0 => PMF.pure []
  | k + 1 => (uniformWord n).bind fun x => (uniformWords n k).map (x :: ·)

/-- The position of `x_{i, b}` in the key: `2i + b`. -/
def pos (i : ℕ) (b : Bool) : ℕ := 2 * i + b.toNat

/-- The secret-key entries a signature on `m` reveals: `⟨x_{pos i mᵢ}⟩_{i < |m|}`. -/
def selectKeys (xs : List (List Bool)) (m : List Bool) : List (List Bool) :=
  (List.range m.length).map fun i => xs.getD (pos i (m.getD i false)) []

/-- `V`'s test: `σ` encodes `|m|` words of `n` bits, the `i`-th a preimage of `y_{pos i mᵢ}`. -/
def Accepts (n : ℕ) (f : List Bool → List Bool) (ys : List (List Bool)) (m σ : List Bool) :
    Prop :=
  ∃ ss : List (List Bool), decodeArgs m.length σ = some ss ∧
    ∀ i < m.length, (ss.getD i []).length = n ∧
      f (ss.getD i []) = ys.getD (pos i (m.getD i false)) []

open Classical in
/-- `V`'s output word: `[true]` (accept) or `[false]`. -/
noncomputable def verifyOut (n : ℕ) (f : List Bool → List Bool) (ys : List (List Bool))
    (m σ : List Bool) : List Bool :=
  if Accepts n f ys m σ then [true] else [false]

/-- **The laws of the Lamport scheme** over `f`: `G` outputs `(⟨f(xs)⟩, ⟨xs⟩)` for uniform `xs`;
`S(⟨xs⟩, m) = ⟨selectKeys xs m⟩` on every key of `2v` words of `n` bits; `V(⟨ys⟩, m, σ)` is
`verifyOut` on every public key of `2v` words. -/
def IsLamport (p : Params) (f : List Bool → List Bool) (impl : Impl Signature.sig) : Prop :=
  Signature.keyGen (sigParams p) impl =
      (uniformWords p.len (2 * p.msgLen)).map (fun xs => (encodeTuple (xs.map f), encodeTuple xs)) ∧
    (∀ xs : List (List Bool), xs.length = 2 * p.msgLen → (∀ x ∈ xs, x.length = p.len) →
      ∀ m : List Bool, m.length = p.msgLen →
        Signature.sign (sigParams p) impl (encodeTuple xs) m =
          PMF.pure (encodeTuple (selectKeys xs m))) ∧
    (∀ ys : List (List Bool), ys.length = 2 * p.msgLen → ∀ m σ : List Bool,
      m.length = p.msgLen →
        Signature.verify (sigParams p) impl (encodeTuple ys) m σ =
          PMF.pure (verifyOut p.len f ys m σ))

/-! ### The signing oracles and the reduction -/

/-- The signing challenger's log. -/
abbrev Log := List (List Bool × List Bool)

/-- The one-time signing challenger answering a message `m` with `ans m` (Attack Game 13.1 with
at most one query): the first message query is answered and logged, the other queries get the
empty word. -/
noncomputable def oracleWith (p : Params) (ans : List Bool → List Bool) :
    Fin 1 × List Bool → StateT Log PMF (List Bool) := fun q log =>
  if Signature.IsMsg (sigParams p) q.2 ∧ (some 1 : Option ℕ).all (fun n => decide (log.length < n)) = true then
    PMF.pure (ans q.2, log ++ [(q.2, ans q.2)])
  else PMF.pure ([], log)

/-- The real answer: `S(xs, m)`. -/
def realAns (xs : List (List Bool)) (m : List Bool) : List Bool := encodeTuple (selectKeys xs m)

/-- Signing `m` reveals the entry at position `j`. -/
def Needs (j : ℕ) (m : List Bool) : Prop := ∃ i < m.length, pos i (m.getD i false) = j

open Classical in
/-- The simulated answer of `B` with the embedded position `j`: `S(xs, m)` unless it reveals
position `j`, the empty word otherwise. -/
noncomputable def simAns (j : ℕ) (xs : List (List Bool)) (m : List Bool) : List Bool :=
  if Needs j m then [] else realAns xs m

/-- The adversary's input: the parameters and the public key `⟨ys⟩`. -/
def advInput (p : Params) (ys : List (List Bool)) : List Bool :=
  encodeTuple [Signature.paramsWord (sigParams p), encodeTuple ys]

/-- `A` against the real one-time signing challenger with the keys `xs`. -/
noncomputable def realRun (p : Params) (f : List Bool → List Bool) (xs : List (List Bool))
    (A : Machine 1) : PMF (List Bool × Log) :=
  A.runWith (oracleWith p (realAns xs)) (advInput p (xs.map f)) []

/-- `A` in `B`'s simulation: public key `(xs.map f).set j y`, signing answers `simAns j xs`. -/
noncomputable def simRun (p : Params) (f : List Bool → List Bool) (j : ℕ) (xs : List (List Bool))
    (y : List Bool) (A : Machine 1) : PMF (List Bool × Log) :=
  A.runWith (oracleWith p (simAns j xs)) (advInput p ((xs.map f).set j y)) []

/-- `B`'s output from `A`'s output word `⟨m, ⟨σ₀, …, σ_{v−1}⟩⟩`: the entry `σ_{⌊j/2⌋}`. -/
noncomputable def post (p : Params) (j : ℕ) (out : List Bool) : List Bool :=
  match decodeArgs 2 out with
  | some [_, σ] =>
    match decodeArgs p.msgLen σ with
    | some ss => ss.getD (j / 2) []
    | none => []
  | _ => []

/-- `B`'s run for the position `j`: `xs ←R ({0,1}^n)^{2v}`, the challenger's `x ←R {0,1}^n`, the
simulation with `y = f(x)` at `j`; the result is `B`'s output with the challenger's state
`some y`. -/
noncomputable def redJ (p : Params) (f : List Bool → List Bool) (A : Machine 1) (j : ℕ) :
    PMF (List Bool × Option (List Bool)) :=
  (uniformWords p.len (2 * p.msgLen)).bind fun xs => (uniformWord p.len).bind fun x =>
    (simRun p f j xs (f x) A).map fun r => (post p j r.1, some (f x))

/-- **The law of the reduction** `B` of Theorem 14.1 with the position law `ρ`: against the
challenger of Attack Game 14.1 (with `q.iters = 1`), the joint law of `B`'s output and the
challenger's final state is `j ← ρ`, then `redJ p f A j`. -/
def ReductionLaw (p : Params) (q : IterOneWay.Params) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (ρ : PMF ℕ) (A B : Machine 1) : Prop :=
  B.runWith (IterOneWay.iowOracle q g) (IterOneWay.paramsWord q) none = ρ.bind (redJ p f A)

/-! ### Basic facts -/

theorem pos_lt {i v : ℕ} (b : Bool) (hi : i < v) : pos i b < 2 * v := by
  cases b <;> simp only [pos, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem pos_inj {i i' : ℕ} {b b' : Bool} (h : pos i b = pos i' b') : i = i' ∧ b = b' := by
  cases b <;> cases b' <;> simp [pos] at h ⊢ <;> omega

theorem pos_div_two (i : ℕ) (b : Bool) : pos i b / 2 = i := by
  cases b <;> simp only [pos, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem getD_map_of_lt {xs : List (List Bool)} {j : ℕ} (f : List Bool → List Bool)
    (h : j < xs.length) : (xs.map f).getD j [] = f (xs.getD j []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem decodeArgs_encodeTuple (xs : List (List Bool)) :
    decodeArgs xs.length (encodeTuple xs) = some xs := by
  have h : ∃ ys : List (List Bool), ys.length = xs.length ∧ encodeTuple ys = encodeTuple xs :=
    ⟨xs, rfl, rfl⟩
  unfold decodeArgs
  rw [dite_eq_left h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)

theorem mem_support_uniformWords {n : ℕ} : ∀ {k : ℕ} {xs : List (List Bool)},
    xs ∈ (uniformWords n k).support → xs.length = k ∧ ∀ x ∈ xs, x.length = n
  | 0, xs, h => by
    simp only [uniformWords, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; simp
  | k + 1, xs, h => by
    simp only [uniformWords, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mem_support_uniformWords hys
    refine ⟨by simp [h1], ?_⟩
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact BitString.length_of_mem_support_uniformList hx
    · exact h2 z hz

/-- **Resampling an entry**: replacing entry `j < k` of `k` uniform words by a fresh uniform word
gives `k` uniform words. -/
theorem uniformWords_resample (n : ℕ) : ∀ (k j : ℕ), j < k →
    (uniformWords n k).bind (fun xs => (uniformWord n).map (fun x => xs.set j x)) =
      uniformWords n k
  | 0, j, h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, _ => by
    simp only [uniformWords, PMF.bind_bind, PMF.bind_map, Function.comp_def, List.set_cons_zero]
    rw [PMF.bind_const]
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _
  | k + 1, j + 1, h => by
    simp only [uniformWords, PMF.bind_bind, PMF.bind_map, Function.comp_def, List.set_cons_succ]
    congr 1
    funext y
    have ih := uniformWords_resample n k j (by omega)
    rw [← ih, PMF.map_bind]
    congr 1
    funext ys
    rw [PMF.map_comp]
    rfl

/-! ### Correctness -/

theorem selectKeys_spec (xs : List (List Bool)) {m : List Bool} {i : ℕ} (hi : i < m.length) :
    (selectKeys xs m).getD i [] = xs.getD (pos i (m.getD i false)) [] := by
  unfold selectKeys
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- **Correctness** of every implementation with the Lamport laws. -/
theorem correct_of_isLamport (p : Params) (f : List Bool → List Bool) (impl : Impl Signature.sig)
    (hL : IsLamport p f impl) : Signature.Correct (sigParams p) impl := by
  intro keys hkeys m hm
  rw [hL.1, PMF.support_map] at hkeys
  obtain ⟨xs, hxs, rfl⟩ := hkeys
  obtain ⟨hlen, hwords⟩ := mem_support_uniformWords hxs
  have hm' : m.length = p.msgLen := isMsg_sigParams.1 hm
  unfold Signature.verifyLaw
  rw [hL.2.1 xs hlen hwords m hm', PMF.pure_bind,
    hL.2.2 (xs.map f) (by simp [hlen]) m _ hm']
  have hacc : Accepts p.len f (xs.map f) m (encodeTuple (selectKeys xs m)) := by
    refine ⟨selectKeys xs m, ?_, ?_⟩
    · have := decodeArgs_encodeTuple (selectKeys xs m)
      simpa [selectKeys] using this
    · intro i hi
      have hp : pos i (m.getD i false) < xs.length := hlen ▸ pos_lt _ (hm' ▸ hi)
      rw [selectKeys_spec xs hi, getD_map_of_lt f hp]
      refine ⟨hwords _ ?_, rfl⟩
      rw [List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
  simp [verifyOut, hacc]

/-! ### Events of the proof -/

/-- The log contains a query whose signature reveals position `j` (the simulation's bad event). -/
def Bad (j : ℕ) (log : Log) : Prop := ∃ e ∈ log, Needs j e.1

/-- The invariant of the one-time signing challenger: at most one logged query, a message. -/
def Inv (p : Params) (log : Log) : Prop := log.length ≤ 1 ∧ ∀ e ∈ log, e.1.length = p.msgLen

/-- `A`'s run `r` against the keys `xs` wins Attack Game 13.1. -/
def WinR (p : Params) (f : List Bool → List Bool) (xs : List (List Bool))
    (r : List Bool × Log) : Prop :=
  ∃ m σ : List Bool, decodeArgs 2 r.1 = some [m, σ] ∧ m.length = p.msgLen ∧
    Accepts p.len f (xs.map f) m σ ∧ m ∉ r.2.map Prod.fst

/-- `A`'s run `r` wins at the position `j`: a valid forgery whose signature uses position `j`,
and no logged query reveals `j`. -/
def GoodR (p : Params) (f : List Bool → List Bool) (xs : List (List Bool)) (j : ℕ)
    (r : List Bool × Log) : Prop :=
  ∃ m σ : List Bool, decodeArgs 2 r.1 = some [m, σ] ∧ m.length = p.msgLen ∧
    Accepts p.len f (xs.map f) m σ ∧ (∃ i < p.msgLen, pos i (m.getD i false) = j) ∧ ¬Bad j r.2

/-- `B`'s output from `A`'s run `r` with the position `j` is an `n`-bit preimage of `y`. -/
def OWWin (p : Params) (f : List Bool → List Bool) (y : List Bool) (j : ℕ)
    (r : List Bool × Log) : Prop :=
  (post p j r.1).length = p.len ∧ f (post p j r.1) = y

/-- `B`'s output with the challenger's state is a win of Attack Game 14.1 (`d = 1`). -/
def OwOk (p : Params) (f : List Bool → List Bool) (z : List Bool × Option (List Bool)) : Prop :=
  ∃ y, z.2 = some y ∧ z.1.length = p.len ∧ f z.1 = y

theorem exists_getD_ne {a b : List Bool} (h : a.length = b.length) (hne : a ≠ b) :
    ∃ i < a.length, a.getD i false ≠ b.getD i false := by
  by_contra H
  push Not at H
  apply hne
  refine List.ext_getElem h fun i h1 h2 => ?_
  have := H i h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- **A win has a good position**: if the log has at most one message and `A` wins, some
position `j < 2v` is good. -/
theorem win_imp_good (p : Params) (f : List Bool → List Bool) (xs : List (List Bool))
    (hv : 1 ≤ p.msgLen) (r : List Bool × Log) (hinv : Inv p r.2) (h : WinR p f xs r) :
    ∃ j < 2 * p.msgLen, GoodR p f xs j r := by
  obtain ⟨m, σ, hd, hm, hacc, hnot⟩ := h
  have hi : ∃ i < p.msgLen, ∀ e ∈ r.2, e.1.getD i false ≠ m.getD i false := by
    obtain ⟨hlen, hall⟩ := hinv
    match hr : r.2, hlen, hall, hnot with
    | [], _, _, _ => exact ⟨0, hv, by simp⟩
    | [e], _, hall, hnot =>
      have hne : e.1 ≠ m := fun h => hnot (by simp [h])
      have hel : e.1.length = m.length := by rw [hall e (by simp), hm]
      obtain ⟨i, hi, hdiff⟩ := exists_getD_ne hel hne
      exact ⟨i, by rw [← hm, ← hel]; exact hi, by simpa using hdiff⟩
    | _ :: _ :: _, hlen, _, _ => simp at hlen
  obtain ⟨i, hi, hdiff⟩ := hi
  refine ⟨pos i (m.getD i false), pos_lt _ hi, m, σ, hd, hm, hacc, ⟨i, hi, rfl⟩, ?_⟩
  rintro ⟨e, he, i', _, hpos⟩
  obtain ⟨rfl, hb⟩ := pos_inj hpos
  exact hdiff e he hb

/-- A good position makes `B`'s output a preimage of `f(x_j)`. -/
theorem good_imp_owWin (p : Params) (f : List Bool → List Bool) (xs : List (List Bool))
    (hlen : xs.length = 2 * p.msgLen) (j : ℕ) (r : List Bool × Log) (h : GoodR p f xs j r) :
    OWWin p f (f (xs.getD j [])) j r := by
  obtain ⟨m, σ, hd, hm, ⟨ss, hss, hall⟩, ⟨i, hi, rfl⟩, -⟩ := h
  have hpost : post p (pos i (m.getD i false)) r.1 = ss.getD i [] := by
    unfold post
    rw [hd]
    simp only
    rw [← hm, hss, pos_div_two]
  obtain ⟨h1, h2⟩ := hall i (hm ▸ hi)
  have hp : pos i (m.getD i false) < xs.length := hlen ▸ pos_lt _ hi
  unfold OWWin
  rw [hpost, ← getD_map_of_lt f hp]
  exact ⟨h1, h2⟩

/-! ### The signing oracles -/

theorem inv_step (p : Params) (ans : List Bool → List Bool) :
    ∀ (q : Fin 1 × List Bool) (s : Log), Inv p s →
      ∀ a s', (a, s') ∈ (oracleWith p ans q s).support → Inv p s' := by
  intro q s hs a s' h
  unfold oracleWith at h
  split_ifs at h with hc
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have h0 : s.length = 0 := by simpa using hc.2
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero h0
    subst hs0
    exact ⟨by simp, by simpa using isMsg_sigParams.1 hc.1⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hs

/-- **Identical until bad**: for the position `j`, the real and the simulated signing oracles agree
until a query reveals position `j`. -/
theorem identicalUntilBad (p : Params) (j : ℕ) (xs : List (List Bool)) :
    ProbOracleComp.IdenticalUntilBad (spec := fun _ : Fin 1 × List Bool => List Bool)
      (oracleWith p (realAns xs)) (oracleWith p (simAns j xs)) (Bad j) := by
  apply OracleComp.IdenticalUntilBad.probOracleComp
  refine ⟨?_, ?_, ?_⟩
  · intro q s _ a s' hs'
    show oracleWith p (realAns xs) q s (a, s') = oracleWith p (simAns j xs) q s (a, s')
    unfold oracleWith
    split_ifs with hc
    · by_cases hn : Needs j q.2
      · have e : simAns j xs q.2 = [] := if_pos hn
        rw [e, PMF.pure_apply, PMF.pure_apply]
        have h1 : (a, s') ≠ (realAns xs q.2, s ++ [(q.2, realAns xs q.2)]) := by
          intro h
          rw [Prod.mk.injEq] at h
          exact hs' ⟨(q.2, realAns xs q.2), by simp [h.2], hn⟩
        have h2 : (a, s') ≠ (([] : List Bool), s ++ [(q.2, ([] : List Bool))]) := by
          intro h
          rw [Prod.mk.injEq] at h
          exact hs' ⟨(q.2, []), by simp [h.2], hn⟩
        rw [if_neg h1, if_neg h2]
      · have e : simAns j xs q.2 = realAns xs q.2 := if_neg hn
        rw [e]
    · rfl
  · intro q s hs x hx
    change x ∈ (oracleWith p (realAns xs) q s).support at hx
    unfold oracleWith at hx
    obtain ⟨e, he, hn⟩ := hs
    split_ifs at hx <;> simp only [PMF.support_pure, Set.mem_singleton_iff] at hx <;> subst hx <;>
      exact ⟨e, by simp [he], hn⟩
  · intro q s hs x hx
    change x ∈ (oracleWith p (simAns j xs) q s).support at hx
    unfold oracleWith at hx
    obtain ⟨e, he, hn⟩ := hs
    split_ifs at hx <;> simp only [PMF.support_pure, Set.mem_singleton_iff] at hx <;> subst hx <;>
      exact ⟨e, by simp [he], hn⟩

/-- The simulation does not read the entry at the embedded position. -/
theorem simAns_set (j : ℕ) (xs : List (List Bool)) (x : List Bool) :
    simAns j (xs.set j x) = simAns j xs := by
  funext m
  unfold simAns
  split_ifs with hn
  · rfl
  · unfold realAns selectKeys
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < m.length := List.mem_range.1 hi
    have hne : ¬j = pos i (m[i]?.getD false) := fun h =>
      hn ⟨i, hi', by rw [List.getD_eq_getElem?_getD]; exact h.symm⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    rw [if_neg hne]

/-! ### Probabilities -/

theorem outer_le_one {α : Type} (μ : PMF α) (s : Set α) : μ.toOuterMeasure s ≤ 1 :=
  (μ.toOuterMeasure_mono (t := Set.univ) (Set.subset_univ _)).trans
    (le_of_eq ((μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)))

/-- An event of a two-stage experiment that implies an event of the first stage. -/
theorem toOuterMeasure_bind_le {α β : Type} (μ : PMF α) (κ : α → PMF β) (E : β → Prop)
    (P : α → Prop) (h : ∀ a ∈ μ.support, ∀ b ∈ (κ a).support, E b → P a) :
    (μ.bind κ).toOuterMeasure {b | E b} ≤ μ.toOuterMeasure {a | P a} := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · by_cases hP : P a
    · rw [Set.indicator_of_mem (show a ∈ {a | P a} from hP)]
      exact mul_le_of_le_one_right' (outer_le_one _ _)
    · rw [Set.indicator_of_notMem (show a ∉ {a | P a} from hP),
        ((κ a).toOuterMeasure_apply_eq_zero_iff _).2
          (Set.disjoint_left.2 fun b hb hE => hP (h a ha b hb hE)), mul_zero]
  · rw [(PMF.apply_eq_zero_iff μ a).2 ha, zero_mul]
    exact zero_le

/-- An event of the first stage that forces an event of the second stage. -/
theorem le_toOuterMeasure_bind {α β : Type} (μ : PMF α) (κ : α → PMF β) (E : β → Prop)
    (P : α → Prop) (h : ∀ a ∈ μ.support, P a → ∀ b ∈ (κ a).support, E b) :
    μ.toOuterMeasure {a | P a} ≤ (μ.bind κ).toOuterMeasure {b | E b} := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases hP : P a
  · rw [Set.indicator_of_mem (show a ∈ {a | P a} from hP)]
    by_cases ha : a ∈ μ.support
    · rw [((κ a).toOuterMeasure_apply_eq_one_iff _).2 (fun b hb => h a ha hP b hb), mul_one]
    · rw [(PMF.apply_eq_zero_iff μ a).2 ha]
      exact zero_le
  · rw [Set.indicator_of_notMem (show a ∉ {a | P a} from hP)]
    exact zero_le

/-- **The real game**: `SIGadv[A]` is at most the probability that `A` wins against uniform keys
and the real one-time signing oracle. -/
theorem forge_le (p : Params) (f : List Bool → List Bool) (impl : Impl Signature.sig)
    (hL : IsLamport p f impl) (A : Machine 1) :
    (Signature.forgeExp (sigParams p) impl (some 1) A).toOuterMeasure
        {o | Signature.Wins (sigParams p) o} ≤
      ∑' xs, uniformWords p.len (2 * p.msgLen) xs *
        (realRun p f xs A).toOuterMeasure {r | WinR p f xs r} := by
  unfold Signature.forgeExp
  rw [hL.1, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun xs => ?_
  by_cases hxs : xs ∈ (uniformWords p.len (2 * p.msgLen)).support
  · obtain ⟨hlen, hwords⟩ := mem_support_uniformWords hxs
    have hO : Signature.signOracle (sigParams p) impl (some 1) (encodeTuple xs) =
        oracleWith p (realAns xs) := by
      funext q log
      unfold Signature.signOracle oracleWith
      split_ifs with hc
      · rw [hL.2.1 xs hlen hwords q.2 (isMsg_sigParams.1 hc.1), PMF.pure_map]
        rfl
      · rfl
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [Function.comp_apply]
    rw [hO]
    refine toOuterMeasure_bind_le _ _ _ _ fun r _ o ho hw => ?_
    split at ho
    · rename_i m σ hd
      rw [PMF.support_map] at ho
      obtain ⟨w, hw', rfl⟩ := ho
      simp only [Signature.Wins] at hw
      obtain ⟨hm, hwt, hnot⟩ := hw
      have hm' := isMsg_sigParams.1 hm
      rw [hL.2.2 (xs.map f) (by simp [hlen]) m σ hm', PMF.support_pure,
        Set.mem_singleton_iff] at hw'
      subst hw'
      refine ⟨m, σ, hd, hm', ?_, hnot⟩
      by_contra hna
      simp [verifyOut, hna] at hwt
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
      subst ho
      simp [Signature.Wins] at hw
  · rw [(PMF.apply_eq_zero_iff _ xs).2 hxs, zero_mul, zero_mul]

/-- **Union bound over the positions**: a win of the real game is a win at one of the `2v`
positions. -/
theorem real_win_le (p : Params) (f : List Bool → List Bool) (xs : List (List Bool))
    (hv : 1 ≤ p.msgLen) (A : Machine 1) :
    (realRun p f xs A).toOuterMeasure {r | WinR p f xs r} ≤
      ∑ j ∈ Finset.range (2 * p.msgLen),
        (realRun p f xs A).toOuterMeasure {r | GoodR p f xs j r} := by
  simp only [PMF.toOuterMeasure_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun r => ?_
  by_cases hw : r ∈ {r | WinR p f xs r}
  · by_cases hr : r ∈ (realRun p f xs A).support
    · have hinv : Inv p r.2 :=
        ProbOracleComp.runWith_invariant _ (Inv p) (inv_step p _) _ [] ⟨by simp, by simp⟩
          r.1 r.2 hr
      obtain ⟨j, hj, hg⟩ := win_imp_good p f xs hv r hinv hw
      rw [Set.indicator_of_mem hw]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun j => Set.indicator {r | GoodR p f xs j r} (realRun p f xs A) r)
        (fun _ _ => zero_le) (Finset.mem_range.2 hj))
      rw [Set.indicator_of_mem (show r ∈ {r | GoodR p f xs j r} from hg)]
    · calc Set.indicator {r | WinR p f xs r} (realRun p f xs A) r ≤ realRun p f xs A r :=
            Set.indicator_le_self _ _ _
        _ = 0 := (PMF.apply_eq_zero_iff _ _).2 hr
        _ ≤ _ := zero_le
  · rw [Set.indicator_of_notMem hw]
    exact zero_le

/-- **The simulation is perfect on good runs**: for `j < 2v`, the real game and `B`'s simulation
with `y = f(x_j)` give every good run the same probability. -/
theorem real_good_eq_sim (p : Params) (f : List Bool → List Bool) (xs : List (List Bool))
    (j : ℕ) (hj : j < xs.length) (A : Machine 1) :
    (realRun p f xs A).toOuterMeasure {r | GoodR p f xs j r} =
      (simRun p f j xs (f (xs.getD j [])) A).toOuterMeasure {r | GoodR p f xs j r} := by
  have hin : (xs.map f).set j (f (xs.getD j [])) = xs.map f := by
    rw [List.getD_eq_getElem _ _ hj,
      show f xs[j] = (xs.map f)[j]'(by simpa using hj) from (List.getElem_map ..).symm]
    exact List.set_getElem_self _
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_congr fun r => ?_
  by_cases hg : r ∈ {r | GoodR p f xs j r}
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg]
    obtain ⟨_, _, _, _, _, _, hb⟩ := hg
    obtain ⟨a, s'⟩ := r
    unfold realRun simRun Machine.runWith
    rw [hin]
    exact (identicalUntilBad p j xs).run_apply _ _ a s' hb
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg]

/-- **`B`'s run for a position `j < 2v`**, after resampling the unused entry `j`: the simulation
on uniform keys `zs` with `y = f(zs_j)`. -/
theorem redJ_eq (p : Params) (f : List Bool → List Bool) (A : Machine 1) (j : ℕ)
    (hj : j < 2 * p.msgLen) :
    redJ p f A j = (uniformWords p.len (2 * p.msgLen)).bind fun zs =>
      (simRun p f j zs (f (zs.getD j [])) A).map fun r => (post p j r.1, some (f (zs.getD j []))) := by
  conv_rhs => rw [← uniformWords_resample p.len _ j hj]
  rw [PMF.bind_bind]
  unfold redJ
  refine Probability.PMF.bind_congr_on_support _ _ _ fun xs hxs => ?_
  obtain ⟨hlen, -⟩ := mem_support_uniformWords hxs
  rw [PMF.bind_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  have hjl : j < xs.length := hlen ▸ hj
  have hget : (xs.set j x).getD j [] = x := by
    rw [List.getD_eq_getElem _ _ (by simpa using hjl)]
    simp
  rw [hget]
  unfold simRun
  rw [simAns_set, List.map_set, List.set_set]

theorem redJ_owOk (p : Params) (f : List Bool → List Bool) (A : Machine 1) (j : ℕ)
    (hj : j < 2 * p.msgLen) :
    (redJ p f A j).toOuterMeasure {z | OwOk p f z} =
      ∑' zs, uniformWords p.len (2 * p.msgLen) zs *
        (simRun p f j zs (f (zs.getD j [])) A).toOuterMeasure
          {r | OWWin p f (f (zs.getD j [])) j r} := by
  rw [redJ_eq p f A j hj, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun zs => ?_
  rw [PMF.toOuterMeasure_map_apply]
  congr 2
  ext r
  simp only [Set.mem_preimage, Set.mem_setOf_eq, OwOk, OWWin, Option.some.injEq]
  constructor
  · rintro ⟨y, rfl, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, rfl, h1, h2⟩

/-- **`B`'s success**: `Σ_{j < 2v} ρ(j) · Pr[B wins | j] ≤ OWadv[B]`. -/
theorem sum_le_iow (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f) (ρ : PMF ℕ) (A B : Machine 1)
    (hB : ReductionLaw p (owParams k p.len) g f ρ A B) :
    ∑ j ∈ Finset.range (2 * p.msgLen), ρ j * (redJ p f A j).toOuterMeasure {z | OwOk p f z} ≤
      (IterOneWay.iowExp (owParams k p.len) g B).toOuterMeasure {w | w = true} := by
  unfold IterOneWay.iowExp
  rw [hB, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (le_toOuterMeasure_bind _ _ _ (OwOk p f) ?_) zero_le) (sum_le_tsum _)
  rintro ⟨w, oy⟩ _ ⟨y, hy, hw, hfy⟩ b hb
  simp only at hy hw hfy
  subst hy
  simp only at hb
  rw [if_pos (show w.length = (owParams k p.len).len from hw), hf w hw, PMF.pure_map,
    PMF.support_pure, Set.mem_singleton_iff] at hb
  simp [hb, hfy]

theorem one_le_ofReal_mul {c : ℝ} (hc : 0 ≤ c) {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : 1 ≤ c * a.toReal) :
    1 ≤ ENNReal.ofReal c * a := by
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (c * a.toReal) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal c * a := by rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal ha]

/-- **Theorem 14.1, the probability bound**: `SIGadv[A] ≤ c · OWadv[B]` (in `ℝ≥0∞`). -/
theorem forge_le_iow (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (impl : Impl Signature.sig) (hv : 1 ≤ p.msgLen) (hf : Computes (owParams k p.len) g f)
    (hL : IsLamport p f impl) (ρ : PMF ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hρ : ∀ j < 2 * p.msgLen, 1 ≤ c * (ρ j).toReal) (A B : Machine 1)
    (hB : ReductionLaw p (owParams k p.len) g f ρ A B) :
    (Signature.forgeExp (sigParams p) impl (some 1) A).toOuterMeasure
        {o | Signature.Wins (sigParams p) o} ≤
      ENNReal.ofReal c *
        (IterOneWay.iowExp (owParams k p.len) g B).toOuterMeasure {w | w = true} := by
  calc _ ≤ ∑' xs, uniformWords p.len (2 * p.msgLen) xs *
          (realRun p f xs A).toOuterMeasure {r | WinR p f xs r} := forge_le p f impl hL A
    _ ≤ ∑' xs, uniformWords p.len (2 * p.msgLen) xs *
          ∑ j ∈ Finset.range (2 * p.msgLen),
            (realRun p f xs A).toOuterMeasure {r | GoodR p f xs j r} :=
        tsum_le_tsum fun xs => mul_le_mul_of_nonneg_left (real_win_le p f xs hv A) zero_le
    _ = ∑ j ∈ Finset.range (2 * p.msgLen), ∑' xs, uniformWords p.len (2 * p.msgLen) xs *
          (realRun p f xs A).toOuterMeasure {r | GoodR p f xs j r} := by
        simp_rw [Finset.mul_sum]
        exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
    _ ≤ ∑ j ∈ Finset.range (2 * p.msgLen), (redJ p f A j).toOuterMeasure {z | OwOk p f z} := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        rw [redJ_owOk p f A j hj']
        refine tsum_le_tsum fun xs => ?_
        by_cases hxs : xs ∈ (uniformWords p.len (2 * p.msgLen)).support
        · obtain ⟨hlen, -⟩ := mem_support_uniformWords hxs
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [real_good_eq_sim p f xs j (hlen ▸ hj') A]
          exact PMF.toOuterMeasure_mono _ fun r hr => good_imp_owWin p f xs hlen j r hr.1
        · rw [(PMF.apply_eq_zero_iff _ _).2 hxs, zero_mul, zero_mul]
    _ ≤ ∑ j ∈ Finset.range (2 * p.msgLen),
          ENNReal.ofReal c * (ρ j * (redJ p f A j).toOuterMeasure {z | OwOk p f z}) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← mul_assoc]
        exact le_mul_of_one_le_left zero_le
          (one_le_ofReal_mul hc (PMF.apply_ne_top _ _) (hρ j (Finset.mem_range.1 hj)))
    _ = ENNReal.ofReal c * ∑ j ∈ Finset.range (2 * p.msgLen),
          ρ j * (redJ p f A j).toOuterMeasure {z | OwOk p f z} := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_iow p k g f hf ρ A B hB) zero_le

/-- **Theorem 14.1, given the reduction.** If `g` computes `f` and is one-way with `k` bits, the
position law `ρ` gives each of the `2v` positions probability at least `1/c`, and every
adversary `A` has a reduction `B` with the reduction law and `cost B ≤ F · cost A`, then every
implementation with the Lamport laws is a secure one-time signature with `λ` bits whenever
`2^λ · c · F ≤ 2^k`. -/
theorem oneTimeSecure_of_reduction (p : Params) (k : ℕ) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (impl : Impl Signature.sig) (hv : 1 ≤ p.msgLen)
    (hf : Computes (owParams k p.len) g f) (hL : IsLamport p f impl)
    (how : IterOneWay.OneWayOnIterates (owParams k p.len) g) (ρ : PMF ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hρ : ∀ j < 2 * p.msgLen, 1 ≤ c * (ρ j).toReal) (F : ℕ)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLaw p (owParams k p.len) g f ρ A B ∧ B.cost ≤ F * A.cost)
    (hpar : (2 : ℝ) ^ p.secBits * (c * F) ≤ 2 ^ k) :
    Signature.QTimeSecure 1 (sigParams p) impl := by
  intro A
  obtain ⟨B, hB, hcost⟩ := hred A
  have key := forge_le_iow p k g f impl hv hf hL ρ c hc hρ A B hB
  have hne : (IterOneWay.iowExp (owParams k p.len) g B).toOuterMeasure {w | w = true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)
  have hadv : prob (Signature.forgeExp (sigParams p) impl (some 1) A)
      (Signature.Wins (sigParams p)) ≤
      c * prob (IterOneWay.iowExp (owParams k p.len) g B) (fun w => w = true) + 0 := by
    rw [add_zero]
    unfold prob
    calc _ ≤ (ENNReal.ofReal c *
          (IterOneWay.iowExp (owParams k p.len) g B).toOuterMeasure {w | w = true}).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) key
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  exact NumberKit.winBits_of_reduction hc le_rfl (Machine.one_le_cost A) hadv hcost (how B)
    (by rw [mul_zero, add_zero]; exact hpar)

/-- The two propositions of `QTimeSignature 1`. -/
theorem qTimeSignature_prop (p : Params) (impl : Impl Signature.sig)
    (hc : Signature.Correct (sigParams p) impl)
    (hs : Signature.QTimeSecure 1 (sigParams p) impl) :
    ∀ i : Fin 2, (QTimeSignature 1 (sigParams p)).prop i (sigParams p) impl := by
  intro i
  show (if i = 0 then Signature.Correct (sigParams p) impl
    else Signature.QTimeSecure 1 (sigParams p) impl)
  split_ifs
  · exact hc
  · exact hs

/-! ### The position sampler with fair coins -/

/-- The loss factor of the fair-coin position sampler `NumberKit.expSampler q t`:
`2^t / ⌊2^t / q⌋` (`= q` when `q ∣ 2^t`). -/
noncomputable def posFactor (q t : ℕ) : ℝ := (2 ^ t : ℝ) / ((2 ^ t / q : ℕ) : ℝ)

theorem posFactor_of_dvd {q t : ℕ} (hq : 1 ≤ q) (h : q ∣ 2 ^ t) : posFactor q t = q := by
  unfold posFactor
  obtain ⟨d, hd⟩ := h
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  have h2 : (2 : ℝ) ^ t = (q : ℝ) * d := by exact_mod_cast hd
  rw [hd, Nat.mul_div_cancel_left _ (by omega), h2]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  field_simp

/-- Every residue below `q` gets at least `⌊2^t / q⌋` of the `2^t` coin outcomes. -/
theorem expSampler_ge {q t a : ℕ} (ha : a < q) :
    ((2 ^ t / q : ℕ) : ℝ≥0∞) * ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ ≤ NumberKit.expSampler q t a := by
  classical
  have hcount : NumberKit.expSampler q t a =
      (((Finset.range (2 ^ t)).filter fun r => r % q = a).card : ℝ≥0∞) *
        ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [NumberKit.expSampler, PMF.map_apply, tsum_fintype]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 2
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp [hr.symm]
    · intro r _ r' _ h; exact Fin.ext h
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact ⟨⟨r, hr.1⟩, by simp [hr.2], rfl⟩
  rw [hcount]
  have hq : 0 < q := by omega
  have hcard : 2 ^ t / q ≤ ((Finset.range (2 ^ t)).filter fun r => r % q = a).card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.range (2 ^ t / q))
      (t := (Finset.range (2 ^ t)).filter fun r => r % q = a) (fun i => a + q * i) ?_ ?_
    · simpa using h
    · intro i hi
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨?_, ?_⟩
      · have h1 : q * (i + 1) ≤ q * (2 ^ t / q) := Nat.mul_le_mul_left _ hi
        have h2 : q * (2 ^ t / q) ≤ 2 ^ t := Nat.mul_div_le _ _
        nlinarith
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · intro i _ i' _ h
      simp only at h
      exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  gcongr

/-- **The fair-coin position sampler**: with `q ≤ 2^t`, every position `j < q` has probability
at least `1 / posFactor q t`. -/
theorem expSampler_posFactor {q t : ℕ} (hq : 1 ≤ q) (ht : q ≤ 2 ^ t) :
    ∀ j < q, 1 ≤ posFactor q t * (NumberKit.expSampler q t j).toReal := by
  intro j hj
  have hd : 0 < 2 ^ t / q := Nat.div_pos ht (by omega)
  have hr : ((2 ^ t / q : ℕ) : ℝ) / 2 ^ t ≤ (NumberKit.expSampler q t j).toReal := by
    have h := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (expSampler_ge (t := t) hj)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at h
    simpa [div_eq_mul_inv] using h
  have hd' : (0 : ℝ) < ((2 ^ t / q : ℕ) : ℝ) := by exact_mod_cast hd
  unfold posFactor
  calc (1 : ℝ) = (2 ^ t : ℝ) / ((2 ^ t / q : ℕ) : ℝ) * (((2 ^ t / q : ℕ) : ℝ) / 2 ^ t) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

/-! ### Sanity checks -/

/-- One-bit messages (`2v = 2`) with one coin: the position guess loses exactly `2`. -/
example : posFactor 2 1 = 2 := by
  rw [posFactor_of_dvd (by norm_num) (by norm_num)]
  norm_num

/-- The empty message reveals no key entry. -/
example (j : ℕ) : ¬Needs j [] := by
  rintro ⟨i, hi, -⟩
  exact absurd hi (Nat.not_lt_zero _)

end Lamport

end Foundations
