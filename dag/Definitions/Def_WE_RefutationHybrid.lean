import Definitions.Def_WE_CircuitSAT
import Mathlib

/-!
# Refutation-indexed witness-encryption hybrids (Resolution / Tseitin core)

This module defines the propositional CNF / Resolution proof-system layer and
hybrid-parameter bookkeeping for refutation-indexed witness encryption (WE)
security reductions (following JKLV 2024 / Jin–Lu–Peng 2026) over the
`AdvancedEncryption.WE.CircuitSAT` NAND-circuit relation.

* `Params` records the circuit dimensions `(n, s)`, refutation length `T`, and
  per-step distinguishing advantage `epsStep`.
* `Lit`, `Clause`, `evalLit`, `evalClause`, `evalCNF` formalize propositional
  CNFs over `N` Boolean wires.
* `resolvent` and `ResDerivable` formalize length-indexed Resolution derivations.
* `tseitinGateClauses` and `tseitinCNF` encode any `Circuit n s` as a CNF over
  `n + 1 + s` wire variables.
-/

namespace AdvancedEncryption.WE.RefutationHybrid

open AdvancedEncryption.WE.CircuitSAT

/-- Parameter bundle for a refutation-indexed WE hybrid reduction. -/
structure Params where
  /-- Number of witness input bits. -/
  n : ℕ
  /-- Number of NAND gates in the circuit. -/
  s : ℕ
  /-- Length (number of Resolution steps) of the UNSAT refutation. -/
  T : ℕ
  /-- Per-step distinguishing advantage between adjacent clause-set hybrids. -/
  epsStep : ℚ

/-- A propositional literal over `N` variables: `(v, true)` is `x_v` and `(v, false)` is `¬x_v`. -/
abbrev Lit (N : ℕ) := Fin N × Bool

/-- A propositional clause as a list of literals. -/
abbrev Clause (N : ℕ) := List (Lit N)

/-- Evaluation of a literal under a Boolean assignment `σ`. -/
def evalLit {N : ℕ} (σ : Fin N → Bool) (l : Lit N) : Bool :=
  if l.2 then σ l.1 else !(σ l.1)

/-- A clause is satisfied by `σ` iff at least one of its literals evaluates to `true`. -/
def evalClause {N : ℕ} (σ : Fin N → Bool) (c : Clause N) : Prop :=
  ∃ l ∈ c, evalLit σ l = true

/-- A CNF formula is satisfied by `σ` iff every clause in it is satisfied by `σ`. -/
def evalCNF {N : ℕ} (σ : Fin N → Bool) (F : List (Clause N)) : Prop :=
  ∀ c ∈ F, evalClause σ c

/-- The Resolution resolvent of `c1` and `c2` on pivot variable `v`:
removes `(v, true)` from `c1` and `(v, false)` from `c2` and concatenates the results. -/
def resolvent {N : ℕ} (v : Fin N) (c1 c2 : Clause N) : Clause N :=
  (c1.filter (fun l => decide (l ≠ (v, true)))) ++
    (c2.filter (fun l => decide (l ≠ (v, false))))

/-- Length-indexed Resolution derivability from a base CNF `F`. -/
inductive ResDerivable {N : ℕ} (F : List (Clause N)) : Clause N → ℕ → Prop
  | axiom_step {c : Clause N} (hc : c ∈ F) : ResDerivable F c 0
  | res_step {c1 c2 : Clause N} {t1 t2 : ℕ} (v : Fin N)
      (h1 : ResDerivable F c1 t1) (h2 : ResDerivable F c2 t2) :
      ResDerivable F (resolvent v c1 c2) (t1 + t2 + 1)

/-- The three Tseitin clauses encoding a single NAND gate `z = !(a && b)`:
`(a ∨ z)`, `(b ∨ z)`, and `(¬a ∨ ¬b ∨ ¬z)`. -/
def tseitinGateClauses {N : ℕ} (a b z : Fin N) : List (Clause N) :=
  [[(a, true), (z, true)],
   [(b, true), (z, true)],
   [(a, false), (b, false), (z, false)]]

/-- Wire `0` represents the constant `true`. -/
def constWire (n s : ℕ) : Fin (n + 1 + s) :=
  ⟨0, by omega⟩

/-- Wire `n + 1 + i` is the output wire of gate `i`. -/
def gateWire {n s : ℕ} (i : Fin s) : Fin (n + 1 + s) :=
  ⟨n + 1 + i.val, by omega⟩

/-- The output wire of a non-empty circuit is the output wire of its last gate `s - 1`. -/
def outWire {n s : ℕ} (hs : 0 < s) : Fin (n + 1 + s) :=
  ⟨n + s, by omega⟩

/-- Tseitin CNF encoding of a NAND circuit `φ : Circuit n s` (`0 < s`), asserting
that wire `0` is `true`, the final gate output wire is `true`, and every gate
satisfies its three NAND Tseitin clauses. -/
def tseitinCNF {n s : ℕ} (φ : Circuit n s) (hs : 0 < s) : List (Clause (n + 1 + s)) :=
  [[(constWire n s, true)], [(outWire hs, true)]] ++
    (List.finRange s).flatMap (fun i =>
      tseitinGateClauses (φ i).1 (φ i).2 (gateWire i))

end AdvancedEncryption.WE.RefutationHybrid
