import Definitions.Def_Foundations_GeneralLamportGame

/-! In the singleton-message corner of Theorem 14.2, containment freeness
alone permits an empty set. The empty signature always verifies even when
the adversary makes no signing query. -/
namespace Foundations.GeneralLamport
def emptyCode (n : ℕ) (_ : Unit) : Finset (Fin n) := ∅
theorem empty_free (n : ℕ) : Free (emptyCode n) :=
  fun _ _ h => (h (Subsingleton.elim ..)).elim
def emptyForge (n : ℕ) (X Y : Type) : Attacker (emptyCode n) X Y where
  query := fun _ => none
  finish := fun _ _ => ⟨(),fun i => False.elim (Finset.notMem_empty _ i.2)⟩

theorem empty_wins {n : ℕ} {X Y : Type} [DecidableEq Y] (f : X → Y) (xs : Table n X) :
    valid (emptyCode n) f (emptyForge n X Y) xs = true := by
  apply decide_eq_true
  exact ⟨by simp [emptyForge],fun i => False.elim (Finset.notMem_empty _ i.2)⟩

end Foundations.GeneralLamport
