import Definitions.Def_WE_JacobianEscapes

theorem AdvancedEncryption.WE.JacobianEscapes.variety_ideal_distinguisher
    {α β K : Type*} [Zero K] (Φ : α → β) (P : β → K) (c : β)
    (hP : AdvancedEncryption.WE.JacobianEscapes.vanishesOnImage Φ P)
    (hc : P c ≠ 0) :
    ∀ r : α, Φ r ≠ c := by
  sorry
