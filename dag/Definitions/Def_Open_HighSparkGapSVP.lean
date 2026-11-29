import Mathlib

/-!
# High-Spark 3-SAT to q-ary Dual-Lattice GapSVP Reduction (Open Problem 1)

This module defines pure combinatorial and linear-algebraic primitives for studying
whether polynomial-size reductions from 3-CNF satisfiability to `q`-ary dual-lattice
`L1`-GapSVP can simultaneously maintain linear spark (`spark(H) > k ≥ m / 2`) over `ZMod q`:

* `Params` collects the modulus, ambient dimensions, gap thresholds, and spark lower bound.
* `l1Norm`, `hammingWeight`, `hammingWeightModQ`, `inDualLattice`, and `isNonzeroVec`
  define integer and modular dual-lattice quantities.
* `hasSparkGt` captures the linear-algebraic spark lower bound over `ZMod q` (excluding
  trivial `qℤ^N` integer multiples).
* `isGapSVPYes` and `isGapSVPNo` define the `L1`-norm `q`-ary dual-lattice GapSVP promise.
* `ThreeCNF`, `evalCNF`, and `isSatCNF` define 3-CNF satisfiability.
* `ArithGate`, `ArithCircuit`, `evalCircuit`, and `isCircuitReduction` formalize
  polynomial-size straight-line arithmetic circuits over `ZMod q` computing the reduction
  matrix from the indicator encoding of a 3-CNF formula.
* `isHighSparkReduction` combines high spark with the 3-SAT to `L1`-GapSVP promise.
-/

namespace OpenProblems.HighSparkGapSVP

/-- Parameters for a high-spark `q`-ary dual-lattice GapSVP instance. -/
structure Params where
  q : ℕ
  N : ℕ
  m : ℕ
  τY : ℕ
  τN : ℕ
  k : ℕ

/-- `L1` norm of an integer vector `w : Fin N → ℤ`. -/
def l1Norm {N : ℕ} (w : Fin N → ℤ) : ℕ :=
  ∑ i : Fin N, (w i).natAbs

/-- Hamming weight of an integer vector `w : Fin N → ℤ`. -/
def hammingWeight {N : ℕ} (w : Fin N → ℤ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => w i ≠ 0)).card

/-- Hamming weight of a modular vector `v : Fin N → ZMod q`. -/
def hammingWeightModQ {q N : ℕ} (v : Fin N → ZMod q) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => v i ≠ 0)).card

/-- Membership in the `q`-ary dual lattice `Λ_q^⊥(H)`: `w^T H = 0 (mod q)`. -/
def inDualLattice {q N m : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (w : Fin N → ℤ) : Prop :=
  ∀ j : Fin m, ∑ i : Fin N, (w i : ZMod q) * H i j = 0

/-- Predicate asserting that an integer vector `w : Fin N → ℤ` is nonzero. -/
def isNonzeroVec {N : ℕ} (w : Fin N → ℤ) : Prop :=
  ∃ i : Fin N, w i ≠ 0

/-- Spark lower bound over `ZMod q`: every nonzero modular dual vector `v ∈ (ZMod q)^N`
satisfying `v^T H = 0` has Hamming weight strictly greater than `k`. -/
def hasSparkGt {q N m : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (k : ℕ) : Prop :=
  ∀ v : Fin N → ZMod q, (∃ i : Fin N, v i ≠ 0) →
    (∀ j : Fin m, ∑ i : Fin N, v i * H i j = 0) → k < hammingWeightModQ v

/-- `L1`-norm `q`-ary dual-lattice GapSVP YES promise: `Λ_q^⊥(H)` contains a nonzero
integer vector of `L1` norm at most `τY`. -/
def isGapSVPYes {q N m : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (τY : ℕ) : Prop :=
  ∃ w : Fin N → ℤ, isNonzeroVec w ∧ inDualLattice H w ∧ l1Norm w ≤ τY

/-- `L1`-norm `q`-ary dual-lattice GapSVP NO promise: every nonzero integer vector in
`Λ_q^⊥(H)` has `L1` norm strictly greater than `τN`. -/
def isGapSVPNo {q N m : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (τN : ℕ) : Prop :=
  ∀ w : Fin N → ℤ, isNonzeroVec w → inDualLattice H w → τN < l1Norm w

/-- A 3-CNF formula with `numVars` variables and `numClauses` clauses; each literal is
a `(variable, polarity)` pair. -/
abbrev ThreeCNF (numVars numClauses : ℕ) : Type :=
  Fin numClauses → Fin 3 → Fin numVars × Bool

/-- Evaluation of a 3-CNF formula under a Boolean assignment `a`. -/
def evalCNF {numVars numClauses : ℕ} (φ : ThreeCNF numVars numClauses)
    (a : Fin numVars → Bool) : Prop :=
  ∀ c : Fin numClauses, ∃ l : Fin 3, a (φ c l).1 = (φ c l).2

/-- Satisfiability of a 3-CNF formula. -/
def isSatCNF {numVars numClauses : ℕ} (φ : ThreeCNF numVars numClauses) : Prop :=
  ∃ a : Fin numVars → Bool, evalCNF φ a

/-- Indicator encoding of a 3-CNF formula `φ` into `ZMod q`: equals `1` if clause `c`,
literal `l` is `(v, b)`, and `0` otherwise. -/
def cnfIndicator {numVars numClauses q : ℕ} (φ : ThreeCNF numVars numClauses)
    (c : Fin numClauses) (l : Fin 3) (v : Fin numVars) (b : Bool) : ZMod q :=
  if φ c l = (v, b) then 1 else 0

/-- A gate in a straight-line arithmetic circuit over `ZMod q` with `s` prior wires. -/
inductive ArithGate (numVars numClauses q : ℕ) (s : ℕ) where
  | input (c : Fin numClauses) (l : Fin 3) (v : Fin numVars) (b : Bool)
  | const (a : ZMod q)
  | add (i j : Fin s)
  | mul (i j : Fin s)

/-- A straight-line arithmetic circuit of size `S` over `ZMod q` taking a 3-CNF formula
as input. -/
inductive ArithCircuit (numVars numClauses q : ℕ) : ℕ → Type where
  | empty : ArithCircuit numVars numClauses q 0
  | snoc {s : ℕ} (prev : ArithCircuit numVars numClauses q s)
      (g : ArithGate numVars numClauses q s) :
      ArithCircuit numVars numClauses q (s + 1)

/-- Evaluate all `S` wires of a straight-line arithmetic circuit on a 3-CNF formula `φ`. -/
def evalCircuit {numVars numClauses q S : ℕ}
    (circ : ArithCircuit numVars numClauses q S)
    (φ : ThreeCNF numVars numClauses) : Fin S → ZMod q :=
  match circ with
  | .empty => Fin.elim0
  | .snoc prev g =>
      let vals := evalCircuit prev φ
      let newVal : ZMod q :=
        match g with
        | .input c l v b => cnfIndicator φ c l v b
        | .const a => a
        | .add i j => vals i + vals j
        | .mul i j => vals i * vals j
      Fin.snoc (α := fun _ => ZMod q) vals newVal

/-- A reduction `red` is computed by a straight-line arithmetic circuit of size `S` over `ZMod q`. -/
def isCircuitReduction {numVars numClauses q N m : ℕ} (S : ℕ)
    (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)) : Prop :=
  ∃ (circ : ArithCircuit numVars numClauses q S) (out : Fin N → Fin m → Fin S),
    ∀ (φ : ThreeCNF numVars numClauses) (i : Fin N) (j : Fin m),
      red φ i j = evalCircuit circ φ (out i j)

/-- A high-spark reduction from 3-CNF to `q`-ary dual-lattice `L1`-GapSVP: every output
matrix has spark strictly greater than `k`, satisfiable formulas map to YES instances
(`L1 ≤ τY`), and unsatisfiable formulas map to NO instances (`L1 > τN`). -/
def isHighSparkReduction {numVars numClauses q N m : ℕ} (τY τN k : ℕ)
    (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)) : Prop :=
  ∀ φ : ThreeCNF numVars numClauses,
    hasSparkGt (red φ) k ∧
    (isSatCNF φ → isGapSVPYes (red φ) τY) ∧
    (¬ isSatCNF φ → isGapSVPNo (red φ) τN)

end OpenProblems.HighSparkGapSVP
