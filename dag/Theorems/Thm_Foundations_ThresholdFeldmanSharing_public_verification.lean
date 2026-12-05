import Definitions.Def_Foundations_ThresholdFeldmanSharing

open Foundations.ThresholdFeldmanSharing Foundations.ThresholdElGamalFull

theorem Foundations.ThresholdFeldmanSharing.public_verification {q k : ℕ} [Fact q.Prime] {G : Type} [CommGroup G] (g : G)
    (hg : g^q=1) (hi : Function.Injective (power (q := q) g)) :
    (∀ (c : Fin k → ZMod q) x y, power g y = expected (commit g c) x ↔ y=share c x) ∧
    (∀ (n : ℕ) (c : Fin n → Fin k → ZMod q) x, (∑ i, share (c i) x) = share (∑ i, c i) x) := by
  sorry
