import Definitions.Def_WE_JacobianEscapes

theorem solution
    {α β K : Type*} [Zero K] (Φ : α → β) (P : β → K) (c : β)
    (hP : AdvancedEncryption.WE.JacobianEscapes.vanishesOnImage Φ P)
    (hc : P c ≠ 0) :
    ∀ r : α, Φ r ≠ c := by
  intro r hr
  apply hc
  rw [← hr]
  exact hP r
