import Definitions.Def_Foundations_GenericLogLazy
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.Field.ZMod

theorem Foundations.IdealRho.birthday_collision (q m : ℕ) [Fact q.Prime]
    {S : Type} (L : ZMod q ↪ S) :
    Fintype.card {f : Fin m → ZMod q // ¬ Function.Injective f} =
      q^m - q.descFactorial m ∧
    ∀ a b c d x : ZMod q, b ≠ d → L (a+b*x) = L (c+d*x) →
      ∃! y : ZMod q, L (a+b*y) = L (c+d*y) := by
  sorry
