import Definitions.Def_Foundations_Game

/-!
# 1-out-of-2 oblivious transfer secure against honest-but-curious parties

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6): oblivious transfer is introduced
in Section 11.6 (p. 451–457), whose protocols are "discussed somewhat informally"; Section 23.3.6.2
(p. 1029) states the two properties of a 1-out-of-2 OT protocol needed against honest-but-curious
adversaries, **sender privacy** ("the receiver learns nothing about the sender's other input
`X^{(1−u)}`") and **receiver privacy** ("the sender learns nothing about the receiver's choice
bit `u`"); Section 23.5.7 (p. 1056–1059) makes them formal as "`Π` semi-securely implements
`F_ot`" (Theorem 23.7) in the universal composability framework, for the three-message protocol of
Figure 23.17. The book has no game-based definition of OT. `OT p` is the standard stand-alone form
of the honest-but-curious notion, in the indistinguishability form that is equivalent to
simulation for OT (below).

**The protocol.** A three-message protocol between a sender with input `(m₀, m₁)`,
`m₀, m₁ ∈ {0,1}^ℓ`, and a receiver with a choice bit `σ`, given as next-message algorithms with
explicit random coins `r_S ∈ {0,1}^{ℓ_S}` (sender) and `r_R ∈ {0,1}^{ℓ_R}` (receiver). This is
the shape of both protocols of the book (Section 11.6.1, and Figure 23.17: `d`, then `(u₀, u₁)`,
then `(v, c₀, c₁)`); a two-message protocol has an empty first message.

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `S1` | `m₀`, `m₁`, `r_S` | `a₁` | no |
| `R1` | `σ`, `r_R`, `a₁` | `b` | no |
| `S2` | `m₀`, `m₁`, `r_S`, `b` | `a₂` | no |
| `R2` | `σ`, `r_R`, `a₁`, `a₂` | `m` | no |

Each receives first the parameters `(1^λ, 1^ℓ, 1^{ℓ_S}, 1^{ℓ_R})`; `σ` is encoded as `[σ]`. The
algorithms are deterministic and the coins are inputs, so that the view of a party — its input, its
coins and the messages it receives — is a well-defined word.

**Propositions.**

1. `Correct`: for all `m₀, m₁ ∈ {0,1}^ℓ`, `σ`, and all coins, the receiver outputs `m_σ`
   (Section 23.5.7: "it is clear that `P_r` outputs `m_σ`").
2. `ReceiverPrivate` with `λ` bits: for all `m₀, m₁ ∈ {0,1}^ℓ` and every distinguisher `A`, the
   sender's views `(m₀, m₁, r_S, b)` for `σ = 0` and for `σ = 1` (coins uniform) satisfy
   `2^λ · advantage² ≤ cost A`.
3. `SenderPrivate` with `λ` bits: for every `σ`, all `(m₀, m₁)` and `(m₀', m₁')` with
   `m_σ = m'_σ`, and every distinguisher `A`, the receiver's views `(σ, r_R, a₁, a₂)` on the two
   sender inputs satisfy `2^λ · advantage² ≤ cost A`.

**Relation to the book's notion.** In the honest-but-curious model with one corrupted party
(Section 23.5.6), security asks for a simulator of the corrupted party's view from its input and
output (the honest party's output is fixed by `Correct`). The sender has no output, so a simulator
exists iff `ReceiverPrivate` (simulate with `σ = 0`). The receiver's output is `m_σ`, and a
simulator exists iff `SenderPrivate` (simulate with `m_{1−σ} = 0^ℓ`; the converse costs a factor
`2` in the advantage, a triangle inequality). The simulators so obtained cost one honest run.
Quantifying the inputs before the distinguisher lets it depend on them, as the environment does.

**Modelling choices.**

* 1-out-of-2 OT of strings of a fixed length `ℓ`, three messages; Section 11.6 treats 1-out-of-`n`.
* Coin lengths `ℓ_S`, `ℓ_R` are parameters, as the propositions sample the coins. A protocol that
  samples `α ←R ℤ_q` derives it from its coins (exactly when `q` is a power of `2`, and within
  statistical distance `q / 2^{ℓ}` by reducing `ℓ ≥ log q` bits modulo `q` otherwise).
* Only honest-but-curious, stand-alone security, as Section 23.3.6.2 requires of the OT used by
  Yao's protocol; malicious and concurrent security (Remark 11.2, Section 23.5) are not covered.

**Cost.** The steps of one run each of `S1`, `R1`, `S2` and `R2` at their worst case, plus the
description length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace OT

/-- The parameters of a 1-out-of-2 OT protocol. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `ℓ`: the sender's strings are in `{0,1}^ℓ`. -/
  msgLen : ℕ
  /-- `ℓ_S`: the sender's coins are uniform in `{0,1}^{ℓ_S}`. -/
  sCoinLen : ℕ
  /-- `ℓ_R`: the receiver's coins are uniform in `{0,1}^{ℓ_R}`. -/
  rCoinLen : ℕ

/-- The algorithms: `S1` (`0`), `R1` (`1`), `S2` (`2`) and `R2` (`3`). -/
abbrev Alg := Fin 4

/-- `S1`, the algorithm `0`: the sender's first message. -/
def Alg.s1 : Alg := 0

/-- `R1`, the algorithm `1`: the receiver's message. -/
def Alg.r1 : Alg := 1

/-- `S2`, the algorithm `2`: the sender's second message. -/
def Alg.s2 : Alg := 2

/-- `R2`, the algorithm `3`: the receiver's output. -/
def Alg.r2 : Alg := 3

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.s1 then
    { name := "S1", inputs := ["m₀", "m₁", "r_S"], outputs := ["a₁"], randomized := false }
  else if a = Alg.r1 then
    { name := "R1", inputs := ["σ", "r_R", "a₁"], outputs := ["b"], randomized := false }
  else if a = Alg.s2 then
    { name := "S2", inputs := ["m₀", "m₁", "r_S", "b"], outputs := ["a₂"], randomized := false }
  else
    { name := "R2", inputs := ["σ", "r_R", "a₁", "a₂"], outputs := ["m"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, 1^{ℓ_S}, 1^{ℓ_R})`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.msgLen, unary p.sCoinLen, unary p.rCoinLen]

/-- `m` is a sender string: it has `ℓ` bits. -/
def IsMsg (p : Params) (m : List Bool) : Prop := m.length = p.msgLen

/-- A transcript of the protocol: `(a₁, b, a₂, m)`. -/
abbrev Transcript := List Bool × List Bool × List Bool × List Bool

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- The law of the transcript of a run on the inputs `(m₀, m₁)` and `σ` with the coins `r_S` and
`r_R` (a point mass: the algorithms are deterministic). -/
noncomputable def run (m₀ m₁ : List Bool) (σ : Bool) (rS rR : List Bool) : PMF Transcript :=
  (out1 impl Alg.s1 (paramsWord p) [m₀, m₁, rS]).bind fun a₁ =>
    (out1 impl Alg.r1 (paramsWord p) [encBit σ, rR, a₁]).bind fun b =>
      (out1 impl Alg.s2 (paramsWord p) [m₀, m₁, rS, b]).bind fun a₂ =>
        (out1 impl Alg.r2 (paramsWord p) [encBit σ, rR, a₁, a₂]).map fun m => (a₁, b, a₂, m)

/-- The law of the coins `(r_S, r_R)` and the transcript of a run with uniform coins. -/
noncomputable def exec (m₀ m₁ : List Bool) (σ : Bool) :
    PMF (List Bool × List Bool × Transcript) :=
  (uniformWord p.sCoinLen).bind fun rS =>
    (uniformWord p.rCoinLen).bind fun rR =>
      (run p impl m₀ m₁ σ rS rR).map fun tr => (rS, rR, tr)

/-- The sender's view: its inputs, its coins and the message it receives,
`(m₀, m₁, r_S, b)`. -/
noncomputable def senderView (m₀ m₁ : List Bool) (σ : Bool) : PMF (List Bool) :=
  (exec p impl m₀ m₁ σ).map fun x => encodeTuple [m₀, m₁, x.1, x.2.2.2.1]

/-- The receiver's view: its input, its coins and the messages it receives,
`(σ, r_R, a₁, a₂)`. -/
noncomputable def receiverView (m₀ m₁ : List Bool) (σ : Bool) : PMF (List Bool) :=
  (exec p impl m₀ m₁ σ).map fun x => encodeTuple [encBit σ, x.2.1, x.2.2.1, x.2.2.2.2.1]

end Algorithms

/-- Correctness: on all inputs and all coins, the receiver outputs `m_σ`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ (m₀ m₁ : List Bool) (σ : Bool) (rS rR : List Bool), IsMsg p m₀ → IsMsg p m₁ →
    rS.length = p.sCoinLen → rR.length = p.rCoinLen →
      ∀ tr ∈ (run p impl m₀ m₁ σ rS rR).support, tr.2.2.2 = if σ then m₁ else m₀

/-- Receiver privacy with `λ` bits: for all sender inputs, the sender's views for `σ = 0` and
`σ = 1` are indistinguishable, `2^λ · advantage² ≤ cost`. -/
def ReceiverPrivate (p : Params) (impl : Impl sig) : Prop :=
  ∀ m₀ m₁ : List Bool, IsMsg p m₀ → IsMsg p m₁ → ∀ A : Machine,
    IndistBits p.secBits A.cost (A.acceptProb (senderView p impl m₀ m₁ false))
      (A.acceptProb (senderView p impl m₀ m₁ true))

/-- Sender privacy with `λ` bits: for every choice bit `σ` and two sender inputs that agree on
`m_σ`, the receiver's views are indistinguishable, `2^λ · advantage² ≤ cost`. -/
def SenderPrivate (p : Params) (impl : Impl sig) : Prop :=
  ∀ (σ : Bool) (m₀ m₁ m₀' m₁' : List Bool), IsMsg p m₀ → IsMsg p m₁ → IsMsg p m₀' →
    IsMsg p m₁' → (if σ then m₁ = m₁' else m₀ = m₀') → ∀ A : Machine,
      IndistBits p.secBits A.cost (A.acceptProb (receiverView p impl m₀ m₁ σ))
        (A.acceptProb (receiverView p impl m₀' m₁' σ))

/-- The cost: one run each of `S1`, `R1`, `S2` and `R2` at their worst-case steps, plus the
description length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.s1).time + (impl.machine Alg.r1).time +
    (impl.machine Alg.s2).time + (impl.machine Alg.r2).time +
    ((impl.machine Alg.s1).descLen + (impl.machine Alg.r1).descLen +
      (impl.machine Alg.s2).descLen + (impl.machine Alg.r2).descLen)

/-! ### Sanity lemmas -/

/-- The sender's view word determines its coins and the message it received. -/
theorem senderView_word_injective (m₀ m₁ rS rS' b b' : List Bool)
    (h : encodeTuple [m₀, m₁, rS, b] = encodeTuple [m₀, m₁, rS', b']) : rS = rS' ∧ b = b' := by
  have := encodeTuple_injective h
  simp only [List.cons.injEq, and_true, true_and] at this
  exact this

/-- Sender privacy is not vacuous when `ℓ ≥ 1`: there are two sender inputs that agree on `m_0`
and differ on `m_1`. -/
theorem exists_distinct_inputs (p : Params) (h : 1 ≤ p.msgLen) :
    ∃ m₀ m₁ m₁' : List Bool, IsMsg p m₀ ∧ IsMsg p m₁ ∧ IsMsg p m₁' ∧ m₁ ≠ m₁' :=
  ⟨List.replicate p.msgLen false, List.replicate p.msgLen false, List.replicate p.msgLen true,
    by simp [IsMsg], by simp [IsMsg], by simp [IsMsg], by
      intro he
      have := congrArg (fun l => l.head?) he
      obtain ⟨k, hk⟩ : ∃ k, p.msgLen = k + 1 := ⟨p.msgLen - 1, by omega⟩
      simp [hk, List.replicate_succ] at this⟩

end OT

/-- A 1-out-of-2 oblivious transfer protocol secure against honest-but-curious parties at the
parameters `p`: correctness (`0`), receiver privacy (`1`) and sender privacy (`2`). -/
def OT (p : OT.Params) : Primitive where
  Params := OT.Params
  params := p
  encodeParams := OT.paramsWord
  Alg := OT.Alg
  sig := OT.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then OT.Correct p impl
    else if i = 1 then OT.ReceiverPrivate p impl
    else OT.SenderPrivate p impl
  cost _ impl := OT.cost impl

end Foundations
