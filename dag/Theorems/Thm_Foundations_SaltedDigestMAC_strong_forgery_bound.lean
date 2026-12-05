import Definitions.Def_Foundations_SaltedDigestMAC

open Cslib Foundations Foundations.SaltedDigestMAC 

theorem Foundations.SaltedDigestMAC.strong_forgery_bound {Q : ℕ} {R D : Type} [Fintype R] [Fintype D] [Nonempty R] [Nonempty D] (A : R → TargetDigestGame.Driver Q) (H : RandomizedDigestSign.W → RandomizedDigestSign.W → RandomizedDigestSign.W) (S : R → Fin Q → RandomizedDigestSign.W → RandomizedDigestSign.W) (V : R → RandomizedDigestSign.W → RandomizedDigestSign.W → Bool) (salt : D → RandomizedDigestSign.W) (hQ : 0 < Q) :
    let den : ℚ := Fintype.card R * Fintype.card D * Fintype.card (Fin Q → D)
    let real := ∑ r, ∑ z : D × (Fin Q → D), SaltedDigestMAC.bit (outerWin A H S V salt r z.2)
    let sig := ∑ r, ∑ z : D × (Fin Q → D), SaltedDigestMAC.bit (innerWin A H S V salt r z.2)
    let tcr := ∑ r, ∑ j, ∑ z : D × (Fin Q → D), SaltedDigestMAC.bit (TargetDigestGame.hashWin (A r) H (S r) (salt ∘ z.2) j (salt z.1))
    (real : ℚ)/den ≤ (sig : ℚ)/den + Q*((tcr : ℚ)/(Q*den)) := by sorry
