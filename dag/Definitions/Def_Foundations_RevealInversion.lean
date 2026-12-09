import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Repeated one-way inversion with adaptive reveals

Boneh–Shoup Lemma 13.5, pp. 539–540. For each fixed adversary coin tape the
strategy can stop with a guess or select the next reveal from the transcript.
The single-instance simulator receives only the challenge image, aborts on
a reveal of its planted index, and samples independent dummy preimages.
The finite experiment counts below are over the challenge, the dummy table,
and the independently guessed slot. -/
namespace Foundations.RevealInversion

variable {I X Y : Type} [DecidableEq I]
abbrev Transcript (I X : Type*) := List (I × X)
abbrev Strategy (I X Y : Type*) := (I → Y) → Transcript I X → I ⊕ (I × X)

def run (A : Strategy I X Y) (ys : I → Y) (reveal : I → Option X) :
    ℕ → Transcript I X → Option ((I × X) × Transcript I X)
  | 0, _ => none
  | t+1, log => match A ys log with
    | .inr ans => some (ans,log)
    | .inl i => (reveal i).bind fun x => run A ys reveal t ((i,x)::log)

def masked (j : I) (xs : I → X) (i : I) : Option X := if i = j then none else some (xs i)

theorem mask_run (A : Strategy I X Y) (ys : I → Y) (xs : I → X) (j : I) :
    ∀ t (log : Transcript I X), j ∉ log.map Prod.fst →
    run A ys (masked j xs) t log =
      (run A ys (fun i => some (xs i)) t log).filter (fun r => decide (j ∉ r.2.map Prod.fst)) := by
  have retain : ∀ t log r, run A ys (fun i => some (xs i)) t log = some r →
      ∀ i ∈ log.map Prod.fst, i ∈ r.2.map Prod.fst := by
    intro t
    induction t with
    | zero => simp [run]
    | succ t ih =>
      intro log r hr i hi
      cases hs : A ys log with
      | inr v => simp [run,hs] at hr; subst r; exact hi
      | inl k => apply ih ((k,xs k)::log) r (by simpa [run,hs] using hr) i (by simp [hi])
  intro t
  induction t with
  | zero => simp [run]
  | succ t ih =>
    intro log hj
    cases hs : A ys log with
    | inr v => simp [run,hs,hj,Option.filter]
    | inl i =>
      by_cases he : i = j
      · subst i
        simp only [run,hs,masked,ite_true,Option.bind_none,Option.bind_some]
        cases hh : run A ys (fun k => some (xs k)) t ((j,xs j)::log) with
        | none => rfl
        | some r => simp [Option.filter,retain _ _ _ hh j (by simp)]
      · simpa [run,hs,masked,he] using ih ((i,xs i)::log) (by simp [hj,Ne.symm he])

variable [DecidableEq Y]

def real (f : X → Y) (A : Strategy I X Y) (t : ℕ) (xs : I → X) : Option I := do
  let ((i,x),log) ← run A (f ∘ xs) (fun i => some (xs i)) t []
  if i ∈ log.map Prod.fst then none else if f x = f (xs i) then some i else none


def reduce (f : X → Y) (A : Strategy I X Y) (t : ℕ) (challenge : Y) (xs : I → X) (j : I) :
    Option X := do
  let ((i,x),_) ← run A (Function.update (f ∘ xs) j challenge) (masked j xs) t []
  if i = j then some x else none

def wins (f : X → Y) (y : Y) (v : Option X) : Bool := v.any (fun x => decide (f x = y))

theorem plant (f : X → Y) (A : Strategy I X Y) (t : ℕ) (xs : I → X) (j : I) (challenge : X) :
    wins f (f challenge) (reduce f A t (f challenge) xs j) ↔
      real f A t (Function.update xs j challenge) = some j := by
  let vs := Function.update xs j challenge
  have hy : Function.update (f ∘ xs) j (f challenge) = f ∘ vs := by
    funext i; by_cases hi : i = j <;> simp [Function.comp_def,vs,Function.update_apply,hi]
  have hmask : masked j xs = masked j vs := by
    funext i; by_cases hi : i = j <;> simp [masked,vs,hi]
  unfold reduce real
  rw [hy,hmask,mask_run A _ vs j _ [] (by simp)]
  cases hr : run A (f ∘ vs) (fun i => some (vs i)) t [] with
  | none => simp [wins]
  | some r =>
    rcases r with ⟨⟨i,x⟩,l⟩
    by_cases hij : i = j <;> by_cases hj : j ∈ l.map Prod.fst <;>
      by_cases hi : i ∈ l.map Prod.fst <;> simp_all [wins,vs,Option.filter,Function.update_apply]

def exchange (j : I) : (X × (I → X)) ≃ (X × (I → X)) where
  toFun z := (z.2 j,Function.update z.2 j z.1)
  invFun z := (z.2 j,Function.update z.2 j z.1)
  left_inv z := by simp
  right_inv z := by simp

open scoped BigOperators

variable [Fintype I] [Fintype X]

/-- Dividing by the challenge-table count gives the repeated success
probability. The single-instance experiment has one additional uniform draw
of a slot, so the equality yields exactly the factor `card I`. -/
theorem count (f : X → Y) (A : Strategy I X Y) (t : ℕ) :
    (∑ j : I, ∑ z : X × (I → X),
      if wins f (f z.1) (reduce f A t (f z.1) z.2 j) then 1 else 0) =
    ∑ z : X × (I → X), if (real f A t z.2).isSome then (1 : ℕ) else 0 := by
  classical
  calc _ = ∑ j : I, ∑ z : X × (I → X), if real f A t z.2 = some j then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              simp_rw [plant]
              exact (exchange (X := X) j).sum_comp (fun z => if real f A t z.2 = some j then (1 : ℕ) else 0)
       _ = _ := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro z _
              cases hv : real f A t z.2 <;> simp

/-- The exact concrete loss for arbitrary finite adversary coins. The inversion
wrapper returns failure on every unplanted output, so the bound is tight for
this wrapper. -/
theorem advantage {R : Type} [Fintype R] [Nonempty R] [Nonempty I] [Nonempty X]
    (f : X → Y) (A : R → Strategy I X Y) (t : ℕ) :
    let good := ∑ r : R, ∑ xs : I → X, if (real f (A r) t xs).isSome then (1 : ℕ) else 0
    let inv := ∑ r : R, ∑ j : I, ∑ z : X × (I → X),
      if wins f (f z.1) (reduce f (A r) t (f z.1) z.2 j) then (1 : ℕ) else 0
    (good : ℚ) / (Fintype.card R * Fintype.card (I → X)) =
      Fintype.card I * ((inv : ℚ) /
        (Fintype.card R * Fintype.card I * Fintype.card X * Fintype.card (I → X))) := by
  classical
  let g := fun r => ∑ xs : I → X, if (real f (A r) t xs).isSome then (1 : ℕ) else 0
  let b := fun r => ∑ j : I, ∑ z : X × (I → X),
    if wins f (f z.1) (reduce f (A r) t (f z.1) z.2 j) then (1 : ℕ) else 0
  have he (r) : b r = Fintype.card X * g r := by
    unfold b
    rw [count f (A r) t,Fintype.sum_prod_type]
    simp [g]
  change ((∑ r, g r : ℕ) : ℚ) / _ = _ * (((∑ r, b r : ℕ) : ℚ) / _)
  simp_rw [he]
  rw [← Finset.mul_sum]
  push_cast
  field_simp

end Foundations.RevealInversion
