import Definitions.Def_Foundations_Impl_HashSign
import Mathlib.Control.Monad.Writer

/-! # Hash-then-MAC against adaptive signing queries (Theorem 8.1)
The forgery rule is strong: a new tag on a previously queried message may
win. Both reductions follow the same adaptive branch as the original forger.
Private MAC and signing randomness can be included in the experiment tape.
-/
namespace Foundations.DigestMAC
open Cslib SigabaNeo
variable {M D T : Type} [DecidableEq M] [DecidableEq D] [DecidableEq T]

abbrev Forger (M T : Type) := OracleComp (fun _ : M => T) (M × T)
abbrev Log (M T : Type) := List (M × T)

/-- A stateful signer is represented by fixing its random tape and indexing calls. -/
def run {X : Type} (S : ℕ → X → T) : (a : Forger X T) → ℕ → (X × T) × Log X T
  | .pure z, _ => (z,[])
  | .liftBind x c, i =>
    let tag := S i x
    let tail := run S (c tag) (i+1)
    (tail.1,(x,tag)::tail.2)

def forwarded (H : M → D) : Forger M T → Forger D T
  | .pure z => .pure (H z.1,z.2)
  | .liftBind m c => .liftBind (H m) (fun t => forwarded H (c t))

def hashedPair (H : M → D) (z : M × T) := (H z.1,z.2)

theorem forward_law (H : M → D) (S : ℕ → D → T) (a : Forger M T) (i : ℕ) :
    run S (forwarded H a) i =
      let z := run (fun j m => S j (H m)) a i
      (hashedPair H z.1,z.2.map (hashedPair H)) := by
  induction a generalizing i with
  | pure z => rfl
  | liftBind x cont ih =>
    change ((run S (forwarded H (cont (S i (H x)))) (i+1)).1,
        (H x,S i (H x))::(run S (forwarded H (cont (S i (H x)))) (i+1)).2) = _
    rw [ih]; rfl

def wins {X : Type} (V : X → T → Bool) (z : (X × T) × Log X T) : Prop :=
  V z.1.1 z.1.2 = true ∧ z.1 ∉ z.2

def findPair (H : M → D) (z : (M × T) × Log M T) : Option (M × M) :=
  ((z.2.find? fun p => decide (p.1 ≠ z.1.1 ∧ H p.1 = H z.1.1))).map fun old => (old.1,z.1.1)

def collides (H : M → D) : Option (M × M) → Prop
  | none => False
  | some (x,y) => x ≠ y ∧ H x = H y

theorem collision_of_mem (H : M → D) (z : (M × T) × Log M T) (p : M × T)
    (hp : p ∈ z.2) (hne : p.1 ≠ z.1.1) (heq : H p.1 = H z.1.1) :
    collides H (findPair H z) := by
  unfold findPair
  cases hf : List.find? (fun t : M × T => decide (t.1 ≠ z.1.1 ∧ H t.1 = H z.1.1)) z.2 with
  | none =>
    have no := List.find?_eq_none.mp hf p hp
    simp [hne,heq] at no
  | some w =>
    have h := List.find?_some hf
    change w.1 ≠ z.1.1 ∧ H w.1 = H z.1.1
    exact of_decide_eq_true h

theorem split_win (H : M → D) (S : ℕ → D → T) (V : D → T → Bool) (a : Forger M T) :
    let z := run (fun j m => S j (H m)) a 0
    wins (fun m t => V (H m) t) z →
      wins V (run S (forwarded H a) 0) ∨ collides H (findPair H z) := by
  intro z hw
  rw [forward_law]
  by_cases h : hashedPair H z.1 ∈ z.2.map (hashedPair H)
  · obtain ⟨old,ho,he⟩ := List.mem_map.mp h
    right
    apply collision_of_mem H z old ho
    · intro eq
      exact hw.2 ((Prod.ext eq (congrArg (fun p : D × T => p.2) he)) ▸ ho)
    · exact congrArg Prod.fst he
  · exact Or.inl ⟨hw.1,h⟩

end Foundations.DigestMAC
