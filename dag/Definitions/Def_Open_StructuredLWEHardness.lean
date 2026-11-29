import Mathlib

/-!
# Open Problem 3 v2: Non-Linear Distinguisher Hardness for Worst-Case High-Spark Dual-GapSVP Structured-LWE

This module defines pure, 100% finite (measure-free, `Fintype` + `ℚ`) primitives
for formalizing non-linear distinguisher hardness of Structured-LWE on worst-case
high-spark, dual-`GapSVP` NO-instance parity-check matrices `H ∈ (ZMod q)^{N × m}`:

* `Params` collects the concrete parameters `(q N m n Be τN S : ℕ)`.
* `isSmallMod q B x` tests whether `x : ZMod q` lies within centered distance `B` of `0`.
* `smallErrorDomain Be` is the finite index type `Fin (2 * Be + 1)` representing centered
  errors in `[-Be, Be]`, mapped into `ZMod q` by `errorVal` and `errorMatrix`.
* `realSample H Z E` computes `H * Z + errorMatrix q N n Be E` over `ZMod q`.
* `realAcceptProb`, `unifAcceptProb`, and `structLWEAdv` define the exact rational
  acceptance probabilities and distinguishing advantage over `Fintype` domains.
* `DistGate`, `DistCircuit`, `evalGate`, `evalPrefix`, and `evalDistCircuit` define
  small-constant straight-line arithmetic distinguisher circuits over `ZMod q` using
  only `{const0, const1, input, add, sub, mul}` with an `isSmallMod` output threshold.
* `l1Norm`, `hammingWeightModQ`, `hasSparkGt`, and `isGapSVPNo` formalize the
  high-spark and dual-`GapSVP` NO-instance conditions on `H`.
* `linearDist` defines a linear threshold distinguisher `isSmallMod q B (∑ i, w i * Y i col)`.
-/

namespace OpenProblems.StructuredLWEHardness

/-- Concrete parameter tuple for High-Spark Dual-GapSVP Structured-LWE hardness. -/
structure Params where
  q : ℕ
  N : ℕ
  m : ℕ
  n : ℕ
  Be : ℕ
  τN : ℕ
  S : ℕ

/-- Decidable centered smallness test `|x|_q ≤ B` in `ZMod q`, avoiding `Nat` subtraction. -/
def isSmallMod (q B : ℕ) (x : ZMod q) : Bool :=
  decide (x.val ≤ B ∨ q ≤ x.val + B)

/-- Finite domain `Fin (2 * Be + 1)` indexing centered integer errors in `[-Be, Be]`. -/
abbrev smallErrorDomain (Be : ℕ) : Type :=
  Fin (2 * Be + 1)

/-- Map an error index `idx : Fin (2 * Be + 1)` to its centered residue `(idx - Be : ZMod q)`. -/
def errorVal (q Be : ℕ) (idx : smallErrorDomain Be) : ZMod q :=
  Int.cast ((idx.val : ℤ) - (Be : ℤ))

/-- Lift an error index table `E` to an `N × n` error matrix over `ZMod q`. -/
def errorMatrix (q N n Be : ℕ) (E : Fin N → Fin n → smallErrorDomain Be) :
    Matrix (Fin N) (Fin n) (ZMod q) :=
  Matrix.of (fun i l => errorVal q Be (E i l))

/-- Structured-LWE sample `Y = H * Z + E (mod q)`. -/
def realSample {q N m n Be : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Fin N → Fin n → smallErrorDomain Be) :
    Matrix (Fin N) (Fin n) (ZMod q) :=
  H * Z + errorMatrix q N n Be E

/-- Embed `Bool` into `ℚ` (`true ↦ 1`, `false ↦ 0`). -/
def boolToRat (b : Bool) : ℚ :=
  if b then 1 else 0

/-- Exact rational acceptance probability of `D` on `realSample H Z E` for uniform `(Z, E)`. -/
def realAcceptProb {q N m n Be : ℕ} [NeZero q]
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (D : Matrix (Fin N) (Fin n) (ZMod q) → Bool) : ℚ :=
  (∑ Z : Matrix (Fin m) (Fin n) (ZMod q),
    ∑ E : Fin N → Fin n → smallErrorDomain Be,
      boolToRat (D (realSample H Z E))) /
  ((Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℚ) *
    (Fintype.card (Fin N → Fin n → smallErrorDomain Be) : ℚ))

/-- Exact rational acceptance probability of `D` on uniform `U ∈ (ZMod q)^{N × n}`. -/
def unifAcceptProb {q N n : ℕ} [NeZero q]
    (D : Matrix (Fin N) (Fin n) (ZMod q) → Bool) : ℚ :=
  (∑ U : Matrix (Fin N) (Fin n) (ZMod q), boolToRat (D U)) /
  (Fintype.card (Matrix (Fin N) (Fin n) (ZMod q)) : ℚ)

/-- Exact distinguishing advantage `|realAcceptProb H D - unifAcceptProb D|` over `ℚ`. -/
def structLWEAdv {q N m n Be : ℕ} [NeZero q]
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (D : Matrix (Fin N) (Fin n) (ZMod q) → Bool) : ℚ :=
  |realAcceptProb (Be := Be) H D - unifAcceptProb D|

/-- A single small-constant arithmetic gate at wire index `k`, referencing wires in `Fin k`. -/
inductive DistGate (N n k : ℕ) where
  | const0 : DistGate N n k
  | const1 : DistGate N n k
  | input (i : Fin N) (l : Fin n) : DistGate N n k
  | add (a b : Fin k) : DistGate N n k
  | sub (a b : Fin k) : DistGate N n k
  | mul (a b : Fin k) : DistGate N n k

/-- Straight-line arithmetic distinguisher circuit of size `S` over `ZMod q`
with inputs in `Matrix (Fin N) (Fin n) (ZMod q)` and only `{0, 1}` constants. -/
structure DistCircuit (N n S : ℕ) where
  gates : ∀ k : Fin S, DistGate N n k.val
  output : Fin S

/-- Evaluate a single gate given the input matrix `Y` and earlier wire values `prev`. -/
def evalGate {q N n k : ℕ} (Y : Matrix (Fin N) (Fin n) (ZMod q))
    (prev : Fin k → ZMod q) : DistGate N n k → ZMod q
  | .const0 => 0
  | .const1 => 1
  | .input i l => Y i l
  | .add a b => prev a + prev b
  | .sub a b => prev a - prev b
  | .mul a b => prev a * prev b

/-- Evaluate the first `t ≤ S` wires of a straight-line circuit on input matrix `Y`. -/
def evalPrefix {q N n S : ℕ} (Y : Matrix (Fin N) (Fin n) (ZMod q))
    (gates : ∀ k : Fin S, DistGate N n k.val) :
    (t : ℕ) → (t ≤ S) → (Fin t → ZMod q)
  | 0, _ => fun i => Fin.elim0 i
  | t + 1, ht =>
      let prev := evalPrefix Y gates t (Nat.le_of_succ_le ht)
      let val := evalGate Y prev (gates ⟨t, ht⟩)
      fun i => if h : i.val < t then prev ⟨i.val, h⟩ else val

/-- Evaluate a small-constant distinguisher circuit `C` on `Y` via `isSmallMod q B`. -/
def evalDistCircuit {q N n S : ℕ} [NeZero q] (B : ℕ)
    (C : DistCircuit N n S) (Y : Matrix (Fin N) (Fin n) (ZMod q)) : Bool :=
  isSmallMod q B (evalPrefix Y C.gates S (le_refl S) C.output)

/-- `ℓ₁` norm `∑ i, |w i|` of an integer vector `w : Fin N → ℤ`. -/
def l1Norm {N : ℕ} (w : Fin N → ℤ) : ℕ :=
  ∑ i : Fin N, (w i).natAbs

/-- Hamming weight `|{i : v i ≠ 0}|` of a vector `v : Fin N → ZMod q`. -/
def hammingWeightModQ {q N : ℕ} (v : Fin N → ZMod q) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => v i ≠ 0)).card

/-- High-spark predicate: every nonzero `v ∈ ker(Hᵀ)` over `ZMod q` has Hamming weight `> k`. -/
def hasSparkGt {q N m : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (k : ℕ) : Prop :=
  ∀ v : Fin N → ZMod q, (∃ i : Fin N, v i ≠ 0) →
    (∀ j : Fin m, ∑ i : Fin N, v i * H i j = 0) → k < hammingWeightModQ v

/-- Dual-`GapSVP` NO-instance predicate: every nonzero `w ∈ Λ_q^⊥(H)` has `ℓ₁` norm `> τN`. -/
def isGapSVPNo {q N m : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (τN : ℕ) : Prop :=
  ∀ w : Fin N → ℤ, (∃ i : Fin N, w i ≠ 0) →
    (∀ j : Fin m, ∑ i : Fin N, (w i : ZMod q) * H i j = 0) → τN < l1Norm w

/-- Linear threshold distinguisher testing `isSmallMod q B (∑ i, w i * Y i col)`. -/
def linearDist {q N n : ℕ} [NeZero q] (w : Fin N → ZMod q) (col : Fin n) (B : ℕ)
    (Y : Matrix (Fin N) (Fin n) (ZMod q)) : Bool :=
  isSmallMod q B (∑ i : Fin N, w i * Y i col)

end OpenProblems.StructuredLWEHardness
