import Definitions.Def_Foundations_HORST

open Foundations Foundations.HORST 
variable {M X Y : Type*} {d : ℕ} (P : M → Finset (Index d)) (f : X → Y) (h : Y × Y → Y)

theorem solution (ell : ℕ) (hw : ∀ m, (P m).card = ell) (hinj : Function.Injective P)
    (pk : Index d → Y) (m m' : M) (hne : m' ≠ m) (σ : (i : P m') → X × List Y)
    (ha : treeVerify P f h (tree h d pk) m' σ) :
    (∃ i : P m', (i : Index d) ∉ P m ∧ f (σ i).1 = pk i) ∨ (∃ u v, u ≠ v ∧ h u = h v) := by
  exact Foundations.HORST.horst_extract P f h ell hw hinj pk m m' hne σ ha
