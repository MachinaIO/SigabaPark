import Mathlib

namespace AdvancedEncryption.WE.DNFThreshold

/-- Concrete parameter bundle for Falsifiable Decomposed-LWE DNF/Threshold
Witness Encryption (ePrint 2026/1609, Goyal--Yadugiri) under a cost cap. -/
structure Params where
  n : ℕ
  numTerms : ℕ
  threshold : ℕ
  costCap : ℕ
  deriving DecidableEq, Repr

/-- A Boolean literal `(i, b)` asserting that input coordinate `i : Fin n` equals `b`. -/
abbrev Literal (n : ℕ) : Type := Fin n × Bool

/-- A conjunction (term) of Boolean literals over `n` variables. -/
abbrev Term (n : ℕ) : Type := List (Literal n)

/-- A Disjunctive Normal Form (DNF) formula as a disjunction of terms over `n` variables. -/
abbrev DNF (n : ℕ) : Type := List (Term n)

/-- Evaluate a conjunctive term `t` on input `x : Fin n → Bool`. -/
def evalTerm {n : ℕ} (t : Term n) (x : Fin n → Bool) : Bool :=
  t.all (fun lit => x lit.1 == lit.2)

/-- Evaluate a DNF formula `φ` on input `x : Fin n → Bool`. -/
def evalDNF {n : ℕ} (φ : DNF n) (x : Fin n → Bool) : Bool :=
  φ.any (fun t => evalTerm t x)

/-- Exact `n`-bit Boolean parity `x 0 ⊕ x 1 ⊕ ... ⊕ x (n - 1)`. -/
def parity {n : ℕ} (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

/-- A term `t` is complete if every input variable `i : Fin n` appears in `t`. -/
def isCompleteTerm {n : ℕ} (t : Term n) : Prop :=
  ∀ i : Fin n, ∃ b : Bool, (i, b) ∈ t

end AdvancedEncryption.WE.DNFThreshold
