import Definitions.Def_WE_JacobianEscapes

theorem AdvancedEncryption.WE.JacobianEscapes.group_algebra_hom_bilinear
    {K G : Type*} [CommRing K] [Monoid G] {d L : ℕ}
    (φ : MonoidAlgebra K G →ₐ[K] Matrix (Fin d) (Fin d) K)
    (a b : MonoidAlgebra K G) (w : Fin L → K) (M : Fin L → MonoidAlgebra K G) :
    (∀ m : MonoidAlgebra K G,
      φ (AdvancedEncryption.WE.JacobianEscapes.twoSidedAction a b m) = φ a * φ m * φ b) ∧
    φ (AdvancedEncryption.WE.JacobianEscapes.twoSidedAction a b (∑ j : Fin L, w j • M j)) =
      ∑ j : Fin L, w j • (φ a * φ (M j) * φ b) := by
  sorry
