import Definitions.Def_Foundations_Game

/-!
# Anonymous key exchange secure against an eavesdropper

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 10.1: an anonymous key
exchange protocol `P = (A, B)` (p. 399), **secure against an eavesdropper** (Attack Game 10.1 and
Definition 10.1, p. 400). One primitive, `AnonKeyExchange p`.

**Two-message protocols.** The book's protocol is a pair of probabilistic machines that "take turns
in sending messages to each other" for any number of rounds. We fix the shape of the protocols of
Chapter 10: Alice sends one message, Bob replies with one message, and each party then holds its
key. This **restricts** the book's notion to two-message (one-round) protocols; protocols with more
rounds are not instances of this primitive. It covers the protocols of the chapter:

* key exchange from a trapdoor function (Section 10.2.1, Fig. 10.1, p. 401–402): `A₁` outputs
  `m₁ = pk` and `st = sk`; `B` samples `x`, replies `m₂ = F(pk, x)` with `k_B = x`;
  `A₂` outputs `k_A = I(sk, m₂)`;
* Diffie–Hellman (Section 10.4, Fig. 10.2, p. 408): `m₁ = g^α`, `st = α`; `B` replies `m₂ = g^β` with
  `k_B = m₁^β`; `A₂` outputs `k_A = m₂^α` (Bob's message does not depend on Alice's, which is
  allowed; the group description is a system parameter, internal to the implementation);
* Merkle puzzles (Section 10.8, Protocol 10.1, p. 418–419): `m₁` is the list of `L` shuffled puzzles,
  `st` Alice's pairs `(kᵢ, sᵢ)` and the permutation; `B` solves one puzzle, replies `m₂ = ℓ` with
  `k_B = s`; `A₂` outputs `k_A = s_ℓ`. The book restarts the protocol when Bob finds two keys
  solving the puzzle; here a restart is not a round, and that rare failure is a failure of
  correctness, which `κ` bounds (below). The quadratic gap of Merkle puzzles is not
  "negligible" in the book's asymptotic sense (p. 419–420), but it is a concrete number of bits
  here: `L` puzzles over `|K| ≈ L` keys give about `2 log₂ L` bits, which `secBits` can state.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `A₁` (Alice, first move) | | `m₁`, `st` | yes |
| `B` (Bob) | `m₁` | `m₂`, `k_B` | yes |
| `A₂` (Alice, last move) | `st`, `m₂` | `k_A` | yes |

Each receives first the parameters `(1^λ, 1^κ)`. `st` is Alice's private state between her moves.
The transcript is `T_P = (m₁, m₂)`. Keys and messages are words of the implementation's choice.

**Propositions.**

1. `Correct`: `Pr[k_A = k_B] ≥ 1 − 2^{-κ}` over the coins of the three algorithms. The book asks
   that "both obtain the same value `k`" (p. 399), that is probability `1`; this holds for every `κ`
   when the protocol is perfectly correct (trapdoor functions, Diffie–Hellman), and `κ` admits the
   rare failure of Merkle puzzles that the book removes by restarting.
2. `EavesdropSecure` with `λ` bits (Attack Game 10.1, Definition 10.1): the adversary
   `Adv : Machine` (no oracles: an eavesdropper only listens) gets `(1^λ, 1^κ, m₁, m₂)` for a run of
   the protocol and outputs a guess `k̂`; it wins if `k̂ = k`, where the shared key `k` is Alice's
   key `k_A`. For every adversary, `2^λ · AnonKEadv[Adv, P] ≤ cost Adv`. (By correctness, the
   choice of `k_A` over `k_B` changes the advantage by at most `2^{-κ}`.)

**Parameter conditions.** With `corrBits = 0` correctness reads `Pr[k_A = k_B] ≥ 0`, which is
vacuous, and the protocol in which Alice and Bob each output an independent random `2λ`-bit key
is "secure": the instantiation must take `corrBits ≥ 1`, in practice `corrBits ≥ λ`. The name
`AnonKeyExchange` refers to the book's notion, but only its two-message protocols are instances
(above).

**Cost.** The steps of one run each of `A₁`, `B` and `A₂` at their worst case (one execution of the
protocol), plus the description length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace KeyExchange

/-- The parameters of an anonymous key exchange protocol. -/
structure Params where
  /-- `λ`: the bits of security against an eavesdropper. -/
  secBits : ℕ
  /-- `κ`: the parties' keys differ with probability at most `2^{-κ}`. -/
  corrBits : ℕ

/-- The algorithms: Alice's first move `A₁` (`0`), Bob `B` (`1`), Alice's last move `A₂` (`2`). -/
abbrev Alg := Fin 3

/-- `A₁`, the algorithm `0`. -/
def Alg.alice1 : Alg := 0

/-- `B`, the algorithm `1`. -/
def Alg.bob : Alg := 1

/-- `A₂`, the algorithm `2`. -/
def Alg.alice2 : Alg := 2

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.alice1 then
    { name := "A1", inputs := [], outputs := ["m1", "st"], randomized := true }
  else if a = Alg.bob then
    { name := "B", inputs := ["m1"], outputs := ["m2", "kB"], randomized := true }
  else
    { name := "A2", inputs := ["st", "m2"], outputs := ["kA"], randomized := true }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^κ)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.corrBits]

/-- The outcome of one execution of the protocol. -/
structure Execution where
  /-- Alice's message `m₁`. -/
  m1 : List Bool
  /-- Bob's reply `m₂`. -/
  m2 : List Bool
  /-- Alice's key `k_A`. -/
  kA : List Bool
  /-- Bob's key `k_B`. -/
  kB : List Bool

/-- One execution of the protocol: `(m₁, st) ← A₁()`, `(m₂, k_B) ← B(m₁)`, `k_A ← A₂(st, m₂)`. -/
noncomputable def execute (p : Params) (impl : Impl sig) : PMF Execution :=
  (out2 impl Alg.alice1 (paramsWord p) []).bind fun a =>
    (out2 impl Alg.bob (paramsWord p) [a.1]).bind fun b =>
      (out1 impl Alg.alice2 (paramsWord p) [a.2, b.1]).map fun kA =>
        { m1 := a.1, m2 := b.1, kA := kA, kB := b.2 }

/-- Correctness: Alice and Bob hold the same key with probability at least `1 − 2^{-κ}`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  1 - ((2 : ℝ) ^ p.corrBits)⁻¹ ≤ prob (execute p impl) fun e => e.kA = e.kB

/-- The eavesdropper's view: the parameters and the transcript `(m₁, m₂)`. -/
def view (p : Params) (e : Execution) : List Bool :=
  encodeTuple [paramsWord p, e.m1, e.m2]

/-- Attack Game 10.1: the law of the adversary's guess `k̂` with the shared key `k = k_A`. -/
noncomputable def keGame (p : Params) (impl : Impl sig) (A : Machine) :
    PMF (List Bool × List Bool) :=
  (execute p impl).bind fun e => (A.run (view p e)).map fun guess => (guess, e.kA)

/-- `AnonKEadv[A, P]`: the probability that the guess is the shared key. -/
noncomputable def advantage (p : Params) (impl : Impl sig) (A : Machine) : ℝ :=
  prob (keGame p impl A) fun r => r.1 = r.2

/-- Security against an eavesdropper with `λ` bits (Definition 10.1): every adversary has
`cost / AnonKEadv ≥ 2^λ`. -/
def EavesdropSecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine, WinBits p.secBits A.cost (advantage p impl A)

/-- The cost: one run each of `A₁`, `B` and `A₂` at their worst-case steps, plus the description
length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.alice1).time + (impl.machine Alg.bob).time + (impl.machine Alg.alice2).time +
    ((impl.machine Alg.alice1).descLen + (impl.machine Alg.bob).descLen +
      (impl.machine Alg.alice2).descLen)

/-- Sanity: security with `λ` bits bounds every adversary's advantage by `cost / 2^λ`. -/
theorem advantage_le_of_secure (p : Params) (impl : Impl sig) (h : EavesdropSecure p impl)
    (A : Machine) : advantage p impl A ≤ A.cost / (2 : ℝ) ^ p.secBits := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ p.secBits := by positivity
  rw [le_div_iff₀ h2, mul_comm]
  exact h A

end KeyExchange

/-- An anonymous two-message key exchange protocol at the parameters `p`: correctness (`0`) and
security against an eavesdropper (`1`). -/
def AnonKeyExchange (p : KeyExchange.Params) : Primitive where
  Params := KeyExchange.Params
  params := p
  encodeParams := KeyExchange.paramsWord
  Alg := KeyExchange.Alg
  sig := KeyExchange.sig
  PropIndex := Fin 2
  prop i p impl :=
    -- at `κ = 0` correctness is vacuous (independent keys pass): the claim requires `κ ≥ 1`
    if i = 0 then 1 ≤ p.corrBits ∧ KeyExchange.Correct p impl
    else KeyExchange.EavesdropSecure p impl
  cost _ impl := KeyExchange.cost impl

end Foundations
