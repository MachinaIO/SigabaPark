import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Uniform

/-! Boneh–Shoup, Attack Game 4.4 and Theorem 4.12 (pp. 155–157).
The uniform sample space is the product of the secret key and the entire permutation family.
Each coordinate of the family is independent and uniform. The search uses a fixed batch of
standard queries and a fixed batch of forward ideal queries; inverse ideal access is also
specified. Query costs count oracle calls, as in the ideal-cipher model. -/

namespace Foundations.IdealCipherSearch

abbrev Family (keys blocks : ℕ) := Fin keys → Equiv.Perm (Fin blocks)
abbrev Sample (keys blocks : ℕ) := Fin keys × Family keys blocks

def ideal {k n : ℕ} (p : Family k n) (j : Fin k) (inverse : Bool) (x : Fin n) : Fin n :=
  if inverse then (p j).symm x else p j x

def standard {k n : ℕ} (s : Sample k n) (x : Fin n) : Fin n := s.2 s.1 x

/-- Generate both complete query batches. The decoder uses only their replies. -/
def queries {k n q : ℕ} (xs : Fin q ↪ Fin n) :
    (Fin q → Fin n) × (Fin k → Fin q → Fin k × Fin n) :=
  (xs, fun j i => (j, xs i))

def decode {k n q : ℕ} (standardReplies : Fin q → Fin n)
    (idealReplies : Fin k → Fin q → Fin n) : Option (Fin k) :=
  (List.finRange k).find? fun j => decide (idealReplies j = standardReplies)

def guess {k n q : ℕ} (xs : Fin q ↪ Fin n) (s : Sample k n) : Option (Fin k) :=
  let batches := queries (k := k) xs
  decode (fun i => standard s (batches.1 i)) (fun j i =>
    let cmd := batches.2 j i
    ideal s.2 cmd.1 false cmd.2)

/-- Counts in the two batches, including all rows even when an earlier row matches. -/
def queryCounts (k q : ℕ) : ℕ × ℕ :=
  (Fintype.card (Fin q), Fintype.card (Fin k × Fin q))


abbrev Query (k n : ℕ) := Fin n ⊕ (Fin k × Bool × Fin n)
abbrev Spec (k n : ℕ) := fun _ : Query k n => Fin n

def reply {k n : ℕ} (s : Sample k n) : Query k n → Fin n :=
  Sum.elim (standard s) (fun (j,d,x) => ideal s.2 j d x)

/-- Execute each entry exactly once and retain its answer in a finite vector. -/
def batch {I A : Type} {spec : I → Type} :
    (n : ℕ) → (Fin n → Cslib.OracleComp spec A) → Cslib.OracleComp spec (Fin n → A)
  | 0, _ => pure Fin.elim0
  | n+1, f => do
    let x ← f 0
    let xs ← batch n (fun i => f i.succ)
    pure (Fin.cons x xs)

def program {k n q : ℕ} (xs : Fin q ↪ Fin n) : Cslib.OracleComp (Spec k n) (Option (Fin k)) := do
  let target ← batch q (fun i => Cslib.OracleComp.query (.inl (xs i)))
  let table ← batch k (fun j => batch q (fun i => Cslib.OracleComp.query (.inr (j,false,xs i))))
  pure (decode target table)

def standardCost {k n : ℕ} : Query k n → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
def idealCost {k n : ℕ} : Query k n → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem batch_cost {I A : Type} {spec : I → Type} (price : I → ℕ) (c : ℕ) (n : ℕ)
    (f : Fin n → Cslib.OracleComp spec A) (hf : ∀ i, Cslib.OracleComp.IsCostBounded price (f i) c) :
    Cslib.OracleComp.IsCostBounded price (batch n f) (n*c) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*c) c]
    apply (hf 0).bind
    intro x
    rw [← Nat.add_zero (n*c)]
    exact (ih (fun i => f i.succ) (fun i => hf i.succ)).bind
      (fun v => Cslib.OracleComp.IsCostBounded.pure (Fin.cons (α := fun _ => A) x v) 0)

theorem program_cost {k n q : ℕ} (xs : Fin q ↪ Fin n) :
    Cslib.OracleComp.IsCostBounded standardCost (program (k := k) xs) q ∧
    Cslib.OracleComp.IsCostBounded idealCost (program (k := k) xs) (k*q) := by
  have both (price : Query k n → ℕ) (a b : ℕ) (h₀ : ∀ i, price (.inl (xs i)) = a)
      (h₁ : ∀ j i, price (.inr (j,false,xs i)) = b) :
      Cslib.OracleComp.IsCostBounded price (program xs) (q*a + k*(q*b) + 0) := by
    rw [Nat.add_zero]
    apply (batch_cost price a q _ (fun i => (h₀ i) ▸ Cslib.OracleComp.IsCostBounded.query (spec := Spec k n) (cost := price) (.inl (xs i)))).bind
    intro target
    have h := batch_cost price (q*b) k _ (fun j => batch_cost price b q _
      (fun i => (h₁ j i) ▸ Cslib.OracleComp.IsCostBounded.query (spec := Spec k n) (cost := price) (.inr (j,false,xs i))))
    simpa using h.bind (fun table => Cslib.OracleComp.IsCostBounded.pure (decode target table) 0)
  exact ⟨by simpa using both standardCost 1 0 (fun _ => rfl) (fun _ _ => rfl),
         by simpa using both idealCost 0 1 (fun _ => rfl) (fun _ _ => rfl)⟩

theorem batch_run {I A : Type} {spec : I → Type} (O : (i : I) → Id (spec i)) (n : ℕ)
    (f : Fin n → Cslib.OracleComp spec A) :
    Cslib.OracleComp.interpret O (batch n f) = fun i => Cslib.OracleComp.interpret O (f i) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [batch,Cslib.OracleComp.interpret_bind,Cslib.OracleComp.interpret_pure,ih]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem program_run {k n q : ℕ} (xs : Fin q ↪ Fin n) (s : Sample k n) :
    Cslib.OracleComp.interpret (m := Id) (reply s) (program xs) = guess xs s := by
  simp only [program,Cslib.OracleComp.interpret_bind,batch_run,Cslib.OracleComp.interpret_query,
    Cslib.OracleComp.interpret_pure]
  rfl

/-- Failure probability in the experiment which samples the family and secret uniformly. -/
noncomputable def failure {k n q : ℕ} [NeZero k] (xs : Fin q ↪ Fin n) : ℝ :=
  ((Cslib.Probability.PMF.uniformOfFintype (Sample k n)).toOuterMeasure
    {s : Sample k n | Cslib.OracleComp.interpret (m := Id) (reply s) (program xs) ≠ some s.1}).toReal

end Foundations.IdealCipherSearch
