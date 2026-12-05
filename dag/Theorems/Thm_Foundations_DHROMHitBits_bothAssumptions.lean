import Definitions.Def_Foundations_DHROMHitBits

open Foundations DHROMHitBits
open SigabaNeo Cslib ROM DLog DHSigncryptionROM DHROMChallengeInversion DHROMQueryLoss

/-- Either interactive DH assumption bounds the random-oracle coordinate-hit probability with an explicit public query factor and a uniform description-inclusive polynomial. -/
theorem Foundations.DHROMHitBits.bothAssumptions : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (bits : ℕ) (A : Machine 1)
    (pre post : ℕ → ℕ → List Word) (slot : ℕ), (∀ a b,(pre a b).length=slot) →
    ICDH G bits ∨ I2CDH G bits →
    WinBits bits (A.time*(K*(1+h.maxInput+h.outLen+A.cost+slot)^d))
      (prob (rows h A G) (fun r => coordinateAt G pre post r ∈ r.2.2)) := by sorry
