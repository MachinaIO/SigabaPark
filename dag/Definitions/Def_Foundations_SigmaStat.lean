import Definitions.Def_Foundations_Sigma

/-!
# Sigma protocols with statistical special HVZK

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6): the Sigma protocols of
Definitions 19.3–19.5 (pp. 772–774, `Foundations.SigmaProtocol`), with item (ii) of special HVZK
(Definition 19.5) weakened from *equal* laws to laws at **statistical distance** at most `2^{−λ}`
(statistical distance: Definition 3.5, p. 83; its characterization as the largest difference of the
probabilities of an event: Theorem 3.10, p. 84).

`SigmaProtocolStat R p` has the propositions

1. `Correct` (Definition 19.3), as in `Foundations.SigmaProtocol`;
2. `SpecialSound` (Definition 19.4), as in `Foundations.SigmaProtocol`;
3. `SpecialSHVZK` (Definition 19.5 with statistical closeness): (i) `Sim(y, c)` always outputs an
   accepting conversation for `y` (`SimAccepting`, unchanged), and (ii) for every `(x, y) ∈ R` and
   every challenge `c ∈ C`, the law of `Sim(y, c)` and the law of `(t, z)` in a conversation of
   `P(x, y)` with challenge `c` are at statistical distance at most `2^{−λ}` (`λ = secBits`):
   for every event `E`, `|Pr[Sim(y, c) ∈ E] − Pr[(t, z) ∈ E]| ≤ 2^{−λ}` (`StatClose`).

   Stated per challenge, it implies the same bound for the laws of the whole conversations
   `(t, c, z)`, `c ←R C`, of Definition 19.5 (ii).

The algorithms, spaces, parameters and cost are those of `Foundations.SigmaProtocol`.

## Why a statistical variant

A `Machine` draws its randomness from fair coins and is stopped by its clock after `time` steps,
so every probability in the law of its output is a multiple of `2^{−time}` (dyadic). The book's
Sigma protocols for prime-order groups sample uniform elements of `Z_q` (e.g. Schnorr's
`α_t ←R Z_q`, Fig. 19.1, p. 756, and its simulator `α_z ←R Z_q`, Example 19.3, p. 774). For an odd
prime `q` the uniform law on `Z_q` (masses `1/q`) is not dyadic, so it cannot be sampled exactly;
an implementation samples a law close to it (e.g. `t` coins reduced mod `q`, at statistical distance
`< q/2^t` from uniform, Example 3.2, p. 85 and Remark 23.5). Then the honest prover's response
`α_t + α c` and the simulator's `α_z` are drawn from *shifted copies* of a non-uniform law, and the
exact equality of item (ii) fails: for Schnorr's protocol this is
`Foundations.Schnorr.not_specialHVZK_of_laws` (Def_Foundations_Impl_Schnorr). Item (ii) of the
book's definition is met exactly only by simulators that do something else (e.g. compute the
witness by brute force and run the prover, at exponential cost), which defeats its purpose. The
book's own remark on sampling (Remark 23.5) is the reason for this primitive: the laws agree up to
statistical distance `q/2^t`, and `t` is the implementation's choice.

This is a primitive of its own, not a correction of `Foundations.SigmaProtocol`: the exact notion
is kept for protocols whose laws are dyadic (e.g. challenge spaces and groups of order `2^k`).
-/

namespace Foundations

open SigabaNeo
open scoped ENNReal

namespace SigmaProtocol

/-- `μ` and `ν` are at statistical distance at most `ε` (Definition 3.5 via Theorem 3.10): every
event has probabilities under `μ` and `ν` that differ by at most `ε`. -/
def StatClose {α : Type} (μ ν : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∀ E : Set α, μ.toOuterMeasure E ≤ ν.toOuterMeasure E + ε ∧
    ν.toOuterMeasure E ≤ μ.toOuterMeasure E + ε

variable (R : Relation)

/-- Statistical special HVZK with `λ` bits (Definition 19.5 with statistical closeness): the
simulator always outputs accepting conversations, and for every `(x, y) ∈ R` and challenge `c` its
law is at statistical distance at most `2^{−λ}` from the law of the real `(t, z)` given `c`. -/
def SpecialSHVZK (p : Params) (impl : Impl sig) : Prop :=
  SimAccepting R p impl ∧
    ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ c, IsChal p c →
      StatClose (simulate p impl y c) (honestGiven p impl x y c) ((2 : ℝ≥0∞) ^ p.secBits)⁻¹

end SigmaProtocol

/-- A Sigma protocol with statistical special HVZK for `R` at the parameters `p`: completeness
(`0`), special soundness (`1`) and statistical special HVZK with `λ` bits (`2`). -/
def SigmaProtocolStat (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) : Primitive where
  Params := SigmaProtocol.Params
  params := p
  encodeParams := SigmaProtocol.paramsWord R
  Alg := SigmaProtocol.Alg
  sig := SigmaProtocol.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then SigmaProtocol.Correct R p impl
    else if i = 1 then SigmaProtocol.SpecialSound R p impl
    else SigmaProtocol.SpecialSHVZK R p impl
  cost _ impl := SigmaProtocol.cost impl

namespace SigmaProtocol

/-- Exact special HVZK implies statistical special HVZK with any number of bits. -/
theorem specialSHVZK_of_specialHVZK (R : Relation) (p : Params) (impl : Impl sig)
    (h : SpecialHVZK R p impl) : SpecialSHVZK R p impl :=
  ⟨h.1, fun x y hxy c hc E => by
    rw [h.2 x y hxy c hc]
    exact ⟨le_self_add, le_self_add⟩⟩

/-- Sanity check: a law is not `0`-close to a law with disjoint support (statistical closeness
is not vacuous). -/
theorem not_statClose_pure {α : Type} {a b : α} (hab : a ≠ b) :
    ¬ StatClose (PMF.pure a) (PMF.pure b) 0 := by
  intro h
  have := (h {a}).1
  simp [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, Ne.symm hab] at this

end SigmaProtocol

end Foundations
