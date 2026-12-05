import Definitions.Def_Foundations_GenericLogLazy
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.Field.ZMod

theorem solution (q m : ℕ) [Fact q.Prime]
    {S : Type} (L : ZMod q ↪ S) :
    Fintype.card {f : Fin m → ZMod q // ¬ Function.Injective f} =
      q^m - q.descFactorial m ∧
    ∀ a b c d x : ZMod q, b ≠ d → L (a+b*x) = L (c+d*x) →
      ∃! y : ZMod q, L (a+b*y) = L (c+d*y) := by
  classical
  constructor
  · rw [Fintype.card_subtype_compl, Fintype.card_congr
      (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (ZMod q))]
    simp
  · intro a b c d x hbd hx
    refine ⟨x, hx, ?_⟩
    intro y hy
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (b-d)*(y-x) = 0 by
      linear_combination (L.injective hy) - (L.injective hx))).resolve_left (sub_ne_zero.mpr hbd)
