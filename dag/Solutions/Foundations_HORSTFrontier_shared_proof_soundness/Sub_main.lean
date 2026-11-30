import Definitions.Def_Foundations_HORSTFrontier

open Foundations Foundations.HORSTFrontier HORST
variable {X Y : Type}

theorem solution {M : Type} {d : ℕ} (P : M → Finset (Index d)) (h : Y × Y → Y)
    (f : X → Y) (pk : Index d → Y) (k : ℕ) (hw : ∀ m, (P m).card=k)
    (hinj : Function.Injective P) (m m' : M) (hm : m'≠m) (openings : (i : P m') → X)
    (a : Proof Y d (selection (P m'))) (fallback : Y)
    (ha : read h d (selection (P m')) a (leaves (P m') f fallback openings) = tree h d pk) :
    (∃ i : P m', (i : Index d)∉P m ∧ f (openings i)=pk i) ∨ (∃ u v, u≠v ∧ h u=h v) := by
  exact Foundations.HORSTFrontier.extract P h f pk k hw hinj m m' hm openings a fallback ha
