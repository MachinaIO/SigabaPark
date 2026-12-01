import Definitions.Def_Foundations_DHROMAdaptiveIdentityHit

open Foundations DHROMAdaptiveIdentityHit
open SigabaNeo Cslib ROM ROMKDF DLog DHSigncryptionROM DHROMChallengeInversion
open scoped ENNReal

/-- Under receiver-interactive or two-sided interactive DH, a public ROM query containing the DH secret at the specified tuple position incurs the native client clock factor with uniform machine cost, for arbitrary identity fields. -/
theorem Foundations.DHROMAdaptiveIdentityHit.identityIndependentLoss : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (bits : ℕ) (A : Machine 1)
    (slot : ℕ),
    ICDH G bits ∨ I2CDH G bits →
    WinBits bits (A.time*(K*(1+h.maxInput+h.outLen+A.cost+slot)^d))
      (prob (rows h A G) (found G slot)) := by sorry
