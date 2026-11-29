import Mathlib

/-!
# High-Spark 3-SAT to q-ary Dual-Lattice GapSVP Reduction — Version 2 (Open Problem 1 v2)

This module formalizes the tightened version of Open Problem 1, sealing the three
formalization loopholes exposed by PR #300 (`Sub_coprime_advice.lean`) in PR #296
(`Def_Open_HighSparkGapSVP`):

1. **Small-constant arithmetic circuits (`SmallGate`, `SmallConstCircuit`):**
   Removes the arbitrary `const (a : ZMod q)` advice gate, allowing only constants `0` and `1`,
   formula indicator inputs, and `+`, `-`, `*` gates.
2. **Polynomial bit-length modulus (`q ≤ 2 ^ (8 * (numVars + numClauses + 1))`):**
   Blocks super-exponential primes `q` capable of packing truth-table lookup polynomials into
   a single field element.
3. **Non-trivial ambient dimensions and no modular wrap-around (`numVars ≤ m`, `2 * m ≤ N`,
   `τN < q`, `2 * k ≥ m`):**
   Blocks degenerate `(N = 2, m = 1, k = 1)` constructions and guarantees that `L1` soundness
   threshold `τN` sits strictly below the modulus `q`.
-/

namespace OpenProblems.HighSparkGapSVP_V2

/-- Parameters for a tightened polynomial-bit-length high-spark `q`-ary dual-lattice
`L1`-GapSVP reduction instance. -/
structure Params where
  q : ℕ
  N : ℕ
  m : ℕ
  τY : ℕ
  τN : ℕ
  k : ℕ
  S : ℕ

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

/-- A gate in a small-constant straight-line arithmetic circuit with `numInputs` inputs
and `w` prior wires. Only constants `0` and `1` are permitted (no arbitrary `ZMod q`
advice constants). -/
inductive SmallGate (numInputs : ℕ) (w : ℕ) where
  | const0
  | const1
  | input (idx : Fin numInputs)
  | add (a b : Fin w)
  | sub (a b : Fin w)
  | mul (a b : Fin w)

/-- Straight-line wire sequence of length `S` built from `SmallGate`. -/
inductive SmallConstWires (numInputs : ℕ) : ℕ → Type where
  | empty : SmallConstWires numInputs 0
  | snoc {w : ℕ} (prev : SmallConstWires numInputs w) (g : SmallGate numInputs w) :
      SmallConstWires numInputs (w + 1)

/-- A small-constant straight-line arithmetic circuit with `numInputs` inputs,
`numOutputs` outputs, and `S` gates. -/
structure SmallConstCircuit (numInputs numOutputs S : ℕ) where
  wires : SmallConstWires numInputs S
  outputs : Fin numOutputs → Fin S

/-- Evaluate all `S` wires of a `SmallConstWires` sequence over `ZMod q`. -/
def evalWires {q numInputs S : ℕ}
    (wires : SmallConstWires numInputs S)
    (x : Fin numInputs → ZMod q) : Fin S → ZMod q :=
  match wires with
  | .empty => Fin.elim0
  | .snoc prev g =>
      let vals := evalWires prev x
      let newVal : ZMod q :=
        match g with
        | .const0 => 0
        | .const1 => 1
        | .input idx => x idx
        | .add a b => vals a + vals b
        | .sub a b => vals a - vals b
        | .mul a b => vals a * vals b
      Fin.snoc (α := fun _ => ZMod q) vals newVal

/-- Evaluate a `SmallConstCircuit` over `ZMod q` on input vector `x`. -/
def evalSmallConstCircuit {q numInputs numOutputs S : ℕ}
    (circ : SmallConstCircuit numInputs numOutputs S)
    (x : Fin numInputs → ZMod q) : Fin numOutputs → ZMod q :=
  fun o => evalWires circ.wires x (circ.outputs o)

/-- Indicator encoding of a 3-CNF formula `φ` into `(ZMod q)^(numClauses * 3 * numVars * 2)`:
the coordinate corresponding to `(c, l, v, b)` is `1` if `φ c l = (v, b)` and `0` otherwise. -/
def encodeCNF {q numVars numClauses : ℕ}
    (φ : ThreeCNF numVars numClauses) :
    Fin (numClauses * 3 * numVars * 2) → ZMod q :=
  fun idx =>
    let b : Bool := idx.val % 2 == 1
    let r1 : ℕ := idx.val / 2
    let vNat : ℕ := r1 % numVars
    let r2 : ℕ := r1 / numVars
    let lNat : ℕ := r2 % 3
    let cNat : ℕ := r2 / 3
    if hc : cNat < numClauses then
      if hl : lNat < 3 then
        if (φ ⟨cNat, hc⟩ ⟨lNat, hl⟩).1.val = vNat ∧ (φ ⟨cNat, hc⟩ ⟨lNat, hl⟩).2 = b then
          1
        else
          0
      else
        0
    else
      0

/-- Flatten a matrix coordinate `(i, j) : Fin N × Fin m` into `Fin (N * m)`. -/
def flatIdx {N m : ℕ} (i : Fin N) (j : Fin m) : Fin (N * m) :=
  ⟨i.val * m + j.val, by
    calc
      i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt (i.val * m)
      _ = (i.val + 1) * m := by rw [← Nat.succ_mul]
      _ ≤ N * m := Nat.mul_le_mul_right m i.isLt⟩

/-- A reduction `red` is computed by a small-constant arithmetic circuit of size `S`
over `ZMod q` (using only constants `0` and `1`, inputs, `+`, `-`, and `*`). -/
def isSmallConstCircuitReduction {numVars numClauses q N m : ℕ} (S : ℕ)
    (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)) : Prop :=
  ∃ circ : SmallConstCircuit (numClauses * 3 * numVars * 2) (N * m) S,
    ∀ (φ : ThreeCNF numVars numClauses) (i : Fin N) (j : Fin m),
      red φ i j = evalSmallConstCircuit circ (encodeCNF φ) (flatIdx i j)

/-- A high-spark reduction from 3-CNF to `q`-ary dual-lattice `L1`-GapSVP: every output
matrix has spark strictly greater than `k`, satisfiable formulas map to YES instances
(`L1 ≤ τY`), and unsatisfiable formulas map to NO instances (`L1 > τN`). -/
def isHighSparkReduction {numVars numClauses q N m : ℕ} (τY τN k : ℕ)
    (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)) : Prop :=
  ∀ φ : ThreeCNF numVars numClauses,
    hasSparkGt (red φ) k ∧
    (isSatCNF φ → isGapSVPYes (red φ) τY) ∧
    (¬ isSatCNF φ → isGapSVPNo (red φ) τN)

/-- Tightened specification for a polynomial-bit-length, small-constant-circuit,
high-spark 3-SAT to `q`-ary dual-lattice `L1`-GapSVP reduction. -/
def isPolyBitHighSparkSpec
    (numVars numClauses q N m τY τN k S : ℕ)
    (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)) : Prop :=
  Nat.Prime q ∧
  q ≤ 2 ^ (8 * (numVars + numClauses + 1)) ∧
  numVars ≤ m ∧
  2 * m ≤ N ∧
  N ≤ 64 * (numVars + numClauses + 1) ^ 2 ∧
  S ≤ 64 * (numVars + numClauses + 1) ^ 4 ∧
  0 < τY ∧
  2 * τY ≤ τN ∧
  τN < q ∧
  k < q ∧
  2 * k ≥ m ∧
  isSmallConstCircuitReduction S red ∧
  isHighSparkReduction τY τN k red

end OpenProblems.HighSparkGapSVP_V2
